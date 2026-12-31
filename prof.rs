//! Which instructions a call runs: one file per call, `program pc count`.
use super::*;
use crate::amm::*;
use crate::core_takeover_tests::many_markets;
use crate::new_market::Terms;
use crate::world::*;
use litesvm::InvocationInspectCallback;
use solana_program_runtime::invoke_context::{Executable, InvokeContext, RegisterTrace};
use solana_svm_transaction::svm_message::SVMMessage as _;
use solana_transaction::sanitized::SanitizedTransaction;
use solana_transaction_context::{instruction::InstructionContext, IndexOfAccount};
use std::collections::BTreeMap;
use std::sync::Mutex;

static SEEN: Mutex<BTreeMap<(String, usize), u64>> = Mutex::new(BTreeMap::new());

struct Count;
impl InvocationInspectCallback for Count {
    fn before_invocation(&self, _: &LiteSVM, _: &SanitizedTransaction, _: &[IndexOfAccount], _: &mut InvokeContext, _: bool) {}
    fn after_invocation(&self, _: &LiteSVM, _: &SanitizedTransaction, _: &[IndexOfAccount], c: &InvokeContext, on: bool) {
        assert!(on, "set SBF_TRACE_DIR");
        c.iterate_vm_traces(&|i: InstructionContext, _: &Executable, t: RegisterTrace| {
            let who = i.get_program_key().unwrap().to_string();
            let mut seen = SEEN.lock().unwrap();
            for regs in t.iter() {
                *seen.entry((who.clone(), regs[11] as usize)).or_default() += 1;
            }
        });
    }
}

fn call(w: &mut World, what: &str, ix: Instruction, signers: &[&Keypair]) {
    SEEN.lock().unwrap().clear();
    let (units, _) = w.send(ix, signers).unwrap();
    let seen = SEEN.lock().unwrap();
    let mut out = String::new();
    let (mut ours, mut theirs) = (0, 0);
    for ((who, pc), n) in seen.iter() {
        let core = *who == w.core.to_string();
        if core { ours += n } else { theirs += n }
        out += &format!("{} {pc} {n}\n", if core { "core" } else { "other" });
    }
    println!("PROF {what}: {units} CU, core insns {ours}, other insns {theirs}, syscalls etc {}", units - ours - theirs);
    let dir = std::env::var("PROF_OUT").unwrap();
    std::fs::write(format!("{dir}/{what}.pcs"), out).unwrap();
}

#[test]
fn profile() {
    let mut w = World::new();
    w.svm.set_invocation_inspect_callback(Count);
    let terms = Terms { trade_fee_bps: 10, funding_cfg: 100 << 32, ..w.terms() };
    // PropAmm, one market: open, more, close
    let one = vec![w.market_with(&terms)];
    let amm = prop_amm(&mut w, 2_000 * U, &one);
    let ann = w.owner(2_000 * U);
    for (what, ask) in [("amm1_open", buy(one[0], U)), ("amm1_more", buy(one[0], U)), ("amm1_close", sell(one[0], 2 * U))] {
        note_marks(&mut w, &amm);
        let ix = fill_ix(&w, &amm, &ann, &[ask]);
        call(&mut w, what, ix, &[&ann.kp]);
    }
    // eight markets held by both
    w.new_dex();
    let markets: Vec<Address> = (0..8).map(|_| w.market_with(&terms)).collect();
    let amm = prop_amm(&mut w, 2_000 * U, &markets);
    let ann = w.owner(2_000 * U);
    for m in &markets { fill(&mut w, &amm, &ann, &[buy(*m, U)]).unwrap(); }
    w.prices(&markets.iter().map(|m| (*m, PRICE + 3 * U + 7)).collect::<Vec<_>>());
    note_marks(&mut w, &amm);
    let ix = fill_ix(&w, &amm, &ann, &[buy(markets[3], U)]);
    call(&mut w, "amm8_one", ix, &[&ann.kp]);
    let asks: Vec<Ask> = markets.iter().map(|m| sell(*m, 3 * U)).collect();
    let ix = fill_ix(&w, &amm, &ann, &asks);
    call(&mut w, "amm8_all", ix, &[&ann.kp]);
    // refresh
    w.wait(2);
    for m in &markets { let p = w.of_market(*m, "markPrice"); w.price(*m, p + U / 7); }
    let ix = w.whole_portfolio_ix(vec![10], ann.pfl);
    call(&mut w, "refresh8", ix, &[]);
    let ix = w.whole_portfolio_ix(vec![10], amm.owner.pfl);
    call(&mut w, "refresh8_other", ix, &[]);
    w.new_dex();
    let m = w.market_with(&terms);
    let (a, b) = (w.owner(100 * U), w.owner(100 * U));
    let ix = w.trade_ix(m, &a, &b, U, 0);
    call(&mut w, "trade1", ix, &[&a.kp, &b.kp]);
    w.wait(2); w.price(m, PRICE + U / 7);
    let ix = w.whole_portfolio_ix(vec![10], a.pfl);
    call(&mut w, "refresh1", ix, &[]);
    // takeover
    for (each, same, what) in [(1, 1, "takeover1"), (8, 8, "takeover8"), (8, 1, "takeover15")] {
        let (mkt, ann, cat) = many_markets(&mut w, each, same);
        w.keeper();
        let ix = w.takeover_ix(mkt, ann.pfl, &cat, u64::MAX);
        call(&mut w, what, ix, &[&cat.kp]);
    }
    // broke
    for (n, broke, what) in [(1, 1, "broke1"), (8, 1, "broke8_1")] {
        w.new_dex();
        let markets: Vec<Address> = (0..n).map(|_| w.market()).collect();
        let (ann, bob) = (w.owner(if n == 1 { 20 * U } else { 90 * U }), w.owner(2_000 * U));
        for (i, m) in markets.iter().enumerate() {
            w.donate(DEPOSIT_BANKRUPTCY_BUFFER, *m, 200 * U);
            w.trade(*m, &ann, &bob, if i == 0 { 2 * U } else { U }).unwrap();
        }
        w.prices_without_keeper(&markets[..broke].iter().map(|m| (*m, 40 * U)).collect::<Vec<_>>());
        let ix = w.whole_portfolio_ix(vec![12], ann.pfl);
        call(&mut w, what, ix, &[]);
    }
    // large positions: 3,000 contracts at 100 dollars, so a notional does not fit in 32 bits
    let big = 1_000 * U;
    w.new_dex();
    let markets: Vec<Address> = (0..8).map(|_| w.market_with(&terms)).collect();
    let (a, b) = (w.owner(2_000 * big), w.owner(2_000 * big));
    let ix = w.trade_ix(markets[0], &a, &b, 3 * big, 0);
    call(&mut w, "big_trade1", ix, &[&a.kp, &b.kp]);
    for m in &markets[1..] { w.trade(*m, &a, &b, 3 * big).unwrap(); }
    w.wait(2);
    w.prices(&markets.iter().map(|m| (*m, PRICE + U / 7)).collect::<Vec<_>>());
    let ix = w.whole_portfolio_ix(vec![10], a.pfl);
    call(&mut w, "big_refresh8", ix, &[]);
}
