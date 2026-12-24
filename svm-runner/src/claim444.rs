//! #444: break Headline point 4 — "with a keeper that refreshes and takes over everything at least every 3 price
//! updates, the buffer pays nothing. (while gains unpaid)". Toly doubts the "3 updates while gains unpaid" part.
//!
//! For A to be "held only by its own unpaid gain, with no lock" (Toly's words), A must first LOSE (draining its
//! own lock to ~0 — cross-margin never drains another market's lock) and THEN rise (an unpaid gain), with no free
//! cash to refill A's lock. A second market C carries a big UNPAID gain so the portfolio stays globally covered
//! without cash. A permissionless refresh (Op 10) then pays A's own gain; the freed cash is swallowed by the
//! OLDER market C's lock deficit (fillLocks fills ascending market number), leaving A naked. One adverse update
//! makes A broke and the keeper's closeBroken makes the BUFFER pay -- though the keeper acted within 3 updates.
//! Control = same price path, same keeper diligence, NO attacker refresh.
use super::*;
use crate::world::*;

fn lk(w: &World, t: &Owner, m: Address) -> u64 { w.of_position(t, m, "lockedMm") }
fn mm(w: &World, t: &Owner, m: Address) -> u64 { w.of_position(t, m, "cachedMm") }
fn pn(w: &World, t: &Owner, m: Address) -> u64 { w.of_position(t, m, "posPnl") }

fn mv(w: &mut World, m: Address, up: bool) -> bool {
    w.wait(2);
    let px = w.of_market(m, "markPrice");
    let d = px * MAX_MOVE_BPS / 10_000;
    w.price_if(m, if up { px + d } else { px.saturating_sub(d) }).is_ok()
}
fn keeper_full(w: &mut World, t: &Owner, k: &Owner, mkts: &[Address]) {
    for _ in 0..2 { let _ = w.send(w.whole_portfolio_ix(vec![10], t.pfl), &[]); }
    for m in mkts { if w.units(t, *m) > 0 && lk(w, t, *m) < mm(w, t, *m) { let _ = w.takeover(*m, t, k); } }
    let _ = w.send(w.whole_portfolio_ix(vec![12], t.pfl), &[]);
}
fn dump(w: &World, tag: &str, t: &Owner, a: Address, c: Address, b: Address) {
    println!("[{tag}] cap={} | A:lk={} mm={} pnl={} px={} | C:lk={} mm={} pnl={} px={} | B:lk={} mm={} px={} | A.buf={}",
        w.of_portfolio(t.pfl,"capital"),
        lk(w,t,a),mm(w,t,a),pn(w,t,a),w.of_market(a,"markPrice"),
        lk(w,t,c),mm(w,t,c),pn(w,t,c),w.of_market(c,"markPrice"),
        lk(w,t,b),mm(w,t,b),w.of_market(b,"markPrice"), w.of_market(a,"buffer"));
}

/// Order B(#0) C(#1) A(#2). A newest -> filled LAST. Phase 1: A falls `adn` (drains A's own lock), C rises `cr`
/// (unpaid coverage), settle. Phase 2: A rises `aup` (A's own unpaid gain), settle. Verbose dumps the state.
fn build(cap: u64, adn: u32, cr: u32, aup: u32, vb: bool) -> Option<(World, Address, Address, Address, Owner, Owner)> {
    let mut w = World::new();
    let b = w.market();
    let c = w.market();
    let a = w.market();
    for m in [a, b, c] { w.donate(DEPOSIT_BUFFER, m, 50_000 * U); w.donate(DEPOSIT_INSURANCE, m, 1); }
    let l = w.owner(500_000_000 * U);
    let k = w.owner(50_000_000 * U);
    let t = w.owner(cap);
    w.trade(b, &t, &l, 10 * U).ok()?;
    w.trade(c, &t, &l, 10 * U).ok()?;
    w.trade(a, &t, &l, 10 * U).ok()?;
    // Phase 1: A down (drain its lock), C up (coverage gain). Keep B flat.
    for i in 0..adn.max(cr) {
        if i < adn && !mv(&mut w, a, false) { return None; }
        if i < cr  && !mv(&mut w, c, true)  { return None; }
    }
    if w.send(w.whole_portfolio_ix(vec![10], t.pfl), &[]).is_err() { return None; }
    if vb { dump(&w, "phase1", &t, a, c, b); }
    // Phase 2: A up (A's own unpaid gain).
    for _ in 0..aup { if !mv(&mut w, a, true) { return None; } }
    if w.send(w.whole_portfolio_ix(vec![10], t.pfl), &[]).is_err() { return None; }
    if vb { dump(&w, "phase2", &t, a, c, b); }
    let _ = l;
    Some((w, a, b, c, t, k))
}

fn trial(cap: u64, adn: u32, cr: u32, aup: u32, vb: bool) -> Option<(i64, i64, bool)> {
    let cush = { let (w, a, _b, _c, t, _k) = build(cap, adn, cr, aup, false)?;
        w.units(&t, a) > 0 && lk(&w,&t,a) < mm(&w,&t,a) && pn(&w,&t,a) > 0 };
    // ATTACK
    let (mut w, a, b, c, t, k) = build(cap, adn, cr, aup, vb)?;
    let ms = [b, c, a];
    keeper_full(&mut w, &t, &k, &ms);
    let abuf0 = w.of_market(a, "buffer");
    if vb { dump(&w, "t0", &t, a, c, b); }
    w.donate(DEPOSIT_INSURANCE, a, 500_000 * U);                   // make A payable
    let _ = w.send(w.whole_portfolio_ix(vec![10], t.pfl), &[]);    // ATTACKER strip (no takeover)
    if vb { dump(&w, "strip", &t, a, c, b); }
    for _ in 0..3 { mv(&mut w, a, false); }
    keeper_full(&mut w, &t, &k, &ms);
    if vb { dump(&w, "after", &t, a, c, b); }
    let atk = abuf0 as i64 - w.of_market(a, "buffer") as i64;
    w.check();
    // CONTROL: no strip
    let (mut w, a, _b, _c, t, k) = build(cap, adn, cr, aup, false)?;
    keeper_full(&mut w, &t, &k, &ms);
    let cbuf0 = w.of_market(a, "buffer");
    w.donate(DEPOSIT_INSURANCE, a, 500_000 * U);
    for _ in 0..3 { mv(&mut w, a, false); }
    keeper_full(&mut w, &t, &k, &ms);
    let ctl = cbuf0 as i64 - w.of_market(a, "buffer") as i64;
    w.check();
    Some((atk, ctl, cush))
}

/// Minimal deterministic replay of the #444 counterexample with its control.
/// ATTACK: one extra permissionless refresh (the "strip") -> buffer pays. CONTROL: identical path, same keeper
/// diligence, no strip -> buffer whole. The ONLY difference is the single permissionless Op 10 call.
#[test]
fn buffer_pays_while_keeper_keeps_up() {
    let (cap, adn, cr, aup) = (301u64 * U, 5u32, 220u32, 6u32);
    println!("== ATTACK (trace) ==");
    let (atk, ctl, cush) = trial(cap, adn, cr, aup, true).expect("state builds");
    println!("cushioned={cush}  ATTACK buffer paid={atk}  CONTROL buffer paid={ctl}");
    assert!(cush, "A must be cushioned (lock<mm, unpaid gain>0) before the strip");
    assert_eq!(ctl, 0, "control: a diligent keeper (<=3 updates) with NO attacker refresh pays nothing");
    assert!(atk > 0, "attack: one permissionless refresh makes the buffer pay while the keeper keeps up");
    println!("\n>>> #444 BROKEN: buffer paid {} ( ${:.6} ) in the attack, 0 in the control.", atk, atk as f64 / 1e6);
}

#[test]
fn verbose_cases() {
    for (cap, adn, cr, aup) in [(400u64, 6u32, 80u32, 8u32), (400, 7, 120, 9), (500, 6, 150, 8), (450, 8, 100, 10)] {
        println!("\n######## cap={cap} adn={adn} cr={cr} aup={aup} ########");
        match trial(cap * U, adn, cr, aup, true) {
            Some((atk, ctl, cush)) => println!(">>> cush={cush} ATTACK paid={atk} CONTROL paid={ctl} delta={}", atk - ctl),
            None => println!(">>> build refused"),
        }
    }
}

#[test]
fn sweep_strip() {
    let mut best: Option<(u64,u32,u32,u32,i64,i64)> = None;
    let mut cush_n = 0;
    for cap in [301u64,305,310,320].map(|x| x*U) {
      for adn in [2u32,3,4,5] {
        for cr in [150u32,180,200,220] {
          for aup in [5u32,6,8,10] {
            if let Some((atk,ctl,cush)) = trial(cap, adn, cr, aup, false) {
              if cush { cush_n += 1; }
              if atk > ctl {
                println!("DIFF cap={} adn={adn} cr={cr} aup={aup} cush={cush} ATTACK={atk} CONTROL={ctl}", cap/U);
                if best.map_or(true,|z| atk-ctl > z.4-z.5) { best = Some((cap,adn,cr,aup,atk,ctl)); }
              }
            }
          }
        }
      }
    }
    println!("cushioned seen: {cush_n}");
    match best {
        Some((cap,adn,cr,aup,atk,ctl)) => { println!("\n=== BEST cap={} adn={adn} cr={cr} aup={aup} ===", cap/U);
            let _ = trial(cap,adn,cr,aup,true); println!(">>> ATTACK={atk} CONTROL={ctl} delta={}", atk-ctl); }
        None => println!("\n>>> NO attack>control in sweep. #444 3-update sentence holds here."),
    }
}
