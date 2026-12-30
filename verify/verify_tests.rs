//! Independent check of the repairs for percolator-lean #461 and #481: the same scenarios on main's program and on
//! the repaired one. Nothing is asserted that differs between them; the numbers are printed.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

const ZERO: i64 = 1 << 62;
/// The dearest price that still counts: the largest premium of these markets is 0.75%.
const TOP: u64 = 100_750_000;

fn funding_terms(w: &World) -> Terms {
    Terms { funding_cfg: 100 << 32, trade_fee_bps: 10, max_staleness: 100_000, ..w.terms() }
}

fn prem(w: &World, m: Address) -> i64 {
    w.of_market(m, "premiumEwma") as i64 - ZERO
}

fn fill(w: &mut World, m: Address, buyer: &Owner, seller: &Owner, units: u64, price: u64) {
    w.send(w.trade_ix(m, buyer, seller, units, price), &[&buyer.kp, &seller.kp])
        .unwrap_or_else(|e| panic!("trade of {units} at {price}: {e}"));
}

/// A market with 100 coins open between Ann and Bob and a premium that trades built up.
fn real_premium() -> (World, Address, Owner, Owner) {
    // the two returned owners are the long, Ann, and a friend to hand over to
    let mut w = World::new();
    let m = w.market_with(&funding_terms(&w));
    let (ann, bob) = (w.owner(100_000 * U), w.owner(100_000 * U));
    let ann2 = w.owner(100_000 * U);
    fill(&mut w, m, &ann, &bob, 100 * U, TOP);
    for i in 0..8 {
        if i % 2 == 0 {
            fill(&mut w, m, &ann2, &ann, 100 * U, TOP);
        } else {
            fill(&mut w, m, &ann, &ann2, 100 * U, TOP);
        }
    }
    (w, m, ann, ann2)
}

/// The attacker adds `more` contracts between two own accounts at `price`, in one fill or in fills of a quarter.
fn open_own(w: &mut World, m: Address, more: u64, price: u64, pieces: bool) -> u64 {
    let (x, y) = (w.owner(1_000_000 * U), w.owner(1_000_000 * U));
    let mut left = more;
    let mut fills = 0;
    while left > 0 {
        let open = w.of_market(m, "oiLong");
        let q = if pieces { left.min(open / 3) } else { left };
        fill(w, m, &x, &y, q, price);
        left -= q;
        fills += 1;
    }
    fills
}

#[test]
fn verify_461_grid() {
    let prices = [("mark", 0u64), ("+0.40%", 100_400_000), ("-0.75%", 99_250_000), ("+0.75%", TOP)];
    for (name, price) in prices {
        for coins in [30u64, 100, 400, 900] {
            for pieces in [false, true] {
                let (mut w, m, ann, ann2) = real_premium();
                // two hand-overs at the mark bring the premium to about half the cap, so a price can be on either side
                fill(&mut w, m, &ann2, &ann, 100 * U, 0);
                fill(&mut w, m, &ann, &ann2, 100 * U, 0);
                let before = prem(&w, m);
                let fees = w.of_market(m, "rewardAccrued");
                let open = w.of_market(m, "oiLong");
                let fills = open_own(&mut w, m, coins * U, price, pieces);
                println!(
                    "GRID own {name:>7} open {} more {coins:>4} {}: premium {before} -> {}, fee {}, fills {fills}",
                    open / U,
                    if pieces { "pieces" } else { "one   " },
                    prem(&w, m),
                    w.of_market(m, "rewardAccrued") - fees,
                );
                w.check();
            }
        }
    }
}

#[test]
fn verify_461_wipe() {
    // one big fill at the mark, the same in quarters, and hand-overs at the mark, each until a tenth is left
    for way in ["one", "pieces", "handovers"] {
        let (mut w, m, _, _) = real_premium();
        let before = prem(&w, m);
        let fees = w.of_market(m, "rewardAccrued");
        let mut fills = 0;
        match way {
            "one" => fills += open_own(&mut w, m, 900 * U, 0, false),
            "pieces" => fills += open_own(&mut w, m, 900 * U, 0, true),
            _ => {
                let (x, y, z) = (w.owner(100_000 * U), w.owner(100_000 * U), w.owner(100_000 * U));
                let q = w.of_market(m, "oiLong") / 3;
                fill(&mut w, m, &x, &y, q, 0);
                fills += 1;
                let mut at_x = true;
                while prem(&w, m) * 10 > before && fills < 40 {
                    let (b, s) = if at_x { (&z, &x) } else { (&x, &z) };
                    fill(&mut w, m, b, s, q, 0);
                    at_x = !at_x;
                    fills += 1;
                }
            }
        }
        println!(
            "WIPE {way:>9}: premium {before} -> {}, fees {}, fills {fills}, open afterwards {}",
            prem(&w, m),
            w.of_market(m, "rewardAccrued") - fees,
            w.of_market(m, "oiLong") / U,
        );
        w.check();
    }
}

/// The issue's attack on a victim who opens $100,000, and ways around the repair.
#[test]
fn verify_461_victim() {
    for way in ["direct", "quarters", "own pair at premium, then hand over", "own pair at mark, re-peg, hand over"] {
        let mut w = World::new();
        let m = w.market_with(&funding_terms(&w));
        let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
        let (x, y, victim) = (w.owner(100_000 * U), w.owner(100_000 * U), w.owner(100_000 * U));
        for _ in 0..16 {
            fill(&mut w, m, &ann, &bob, 1, 104 * U);
        }
        let pegged = prem(&w, m);
        let big = 1_000 * U;
        match way {
            "direct" => fill(&mut w, m, &victim, &x, big, 0),
            "quarters" => {
                let mut left = big;
                while left > 0 {
                    let q = left.min(w.of_market(m, "oiLong") / 3);
                    fill(&mut w, m, &victim, &x, q, 0);
                    left -= q;
                }
            }
            "own pair at premium, then hand over" => {
                let price = 100 * U + (pegged as u64) / 10_000;
                fill(&mut w, m, &x, &y, big, price);
                fill(&mut w, m, &victim, &x, big, 0);
            }
            _ => {
                fill(&mut w, m, &x, &y, big, 0);
                let z = w.owner(100_000 * U);
                for i in 0..16 {
                    let (b, s) = if i % 2 == 0 { (&z, &x) } else { (&x, &z) };
                    fill(&mut w, m, b, s, big / 2, TOP);
                }
                fill(&mut w, m, &victim, &x, big, 0);
            }
        }
        let after = prem(&w, m);
        let fees = w.of_market(m, "rewardAccrued");
        w.keeper();
        let start = w.money(&victim);
        let others = |w: &World| w.money(&x) + w.money(&y) + w.money(&ann) + w.money(&bob);
        let start_others = others(&w);
        w.wait(72_000);
        w.price(m, PRICE);
        w.keeper();
        println!(
            "VICTIM {way}: premium {pegged} -> {after}, all fees {fees}, victim paid {} in 8h, x+y+ann+bob got {}",
            start as i64 - w.money(&victim) as i64,
            others(&w) as i64 - start_others as i64,
        );
        w.check();
    }
}

fn status(w: &World, m: Address) -> (u64, u64, u64, u64) {
    let f = |n| w.of_market(m, n);
    (f("status"), f("buffer"), f("oiLong"), f("oiShort"))
}

/// Clears every position, ends a market that winds down, and says what each owner has then.
fn finish(w: &mut World, m: Address, owners: &[(&str, &Owner)]) {
    w.keeper_if();
    for (_, o) in owners {
        if w.position(o.pfl, m).is_some() && (w.of_market(m, "status") != ACTIVE || w.of_market(m, "oiLong") == 0) {
            let sent = w.send(w.clear_ix(m, o.pfl), &[]);
            if let Err(e) = sent {
                println!("   clear failed: {e}");
            }
        }
    }
    if w.of_market(m, "status") == ACTIVE {
        w.keeper_if();
        w.keeper_if();
    }
    println!("   after clearing: (status, buffer, oiLong, oiShort) {:?}", status(w, m));
    if w.of_market(m, "status") == WINDING_DOWN {
        w.send(w.market_ix(RESOLVE, m), &[]).unwrap();
        for (_, o) in owners {
            if w.position(o.pfl, m).is_some() {
                w.send(w.claim_ix(m, o.pfl), &[]).unwrap();
            }
        }
    }
    for (name, o) in owners {
        println!("   {name}: money {}", w.money(o));
    }
    println!("   pool {} insurance {}", w.of_market(m, "realizedPool"), w.of_market(m, "insurance"));
    w.check();
}

/// Ann goes broke and leaves a crumb on her side. Others have gains and losses that nobody has booked yet.
#[test]
fn verify_481_unsettled() {
    for funding in [false, true] {
        let mut w = World::new();
        let m = if funding {
            w.market_with(&Terms { funding_cfg: 100 << 32, trade_fee_bps: 10, ..w.terms() })
        } else {
            w.market()
        };
        w.donate(DEPOSIT_BUFFER, m, 500 * U);
        w.prices(&[(m, 130 * U)]);
        let (ann, bob, dan) = (w.owner(60 * U), w.owner(1_000 * U), w.owner(100 * U));
        let (cat, eve) = (w.owner(100 * U), w.owner(100 * U));
        let dear = if funding { 130_900_000 } else { 0 };
        fill(&mut w, m, &ann, &bob, 4 * U, dear);
        fill(&mut w, m, &dan, &cat, 4_000, dear);
        // Eve takes some of Bob's short later, lower, so that Eve and Bob stand differently
        w.prices(&[(m, 126 * U)]);
        fill(&mut w, m, &bob, &eve, U, 0);
        w.prices_without_keeper(&[(m, 112 * U)]);
        println!("481 unsettled, funding {funding}: before closing {:?}", status(&w, m));
        w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        println!("   after closing Ann {:?}", status(&w, m));
        finish(&mut w, m, &[("ann", &ann), ("bob", &bob), ("cat", &cat), ("dan", &dan), ("eve", &eve)]);
    }
}

/// Two longs go broke: the big one is covered by the buffer with a dollar left, the small one after it is not. Who of
/// the two shorts bears the small one's debt?
#[test]
fn verify_481_two_broke() {
    for bob_first in [true, false] {
        let mut w = World::new();
        let m = w.market();
        w.prices(&[(m, 130 * U)]);
        let (ann, eve) = (w.owner(52_000 * U), w.owner(40 * U));
        let (bob, cat) = (w.owner(100_000 * U), w.owner(100_000 * U));
        fill(&mut w, m, &ann, &bob, 2_000 * U, 0);
        fill(&mut w, m, &ann, &cat, 2_000 * U, 0);
        fill(&mut w, m, &eve, &cat, 3 * U, 0);
        w.donate(DEPOSIT_BUFFER, m, 20_001 * U);
        w.prices_without_keeper(&[(m, 112 * U)]);
        w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        println!("481 two broke, {} first: after Ann {:?}", if bob_first { "Bob" } else { "Cat" }, status(&w, m));
        let (first, second) = if bob_first { (&bob, &cat) } else { (&cat, &bob) };
        w.refresh(first.pfl);
        let r = w.send(w.whole_portfolio_ix(vec![12], eve.pfl), &[]);
        println!("   closing Eve: {} -> {:?}", r.map_or_else(|e| e, |_| "ok".into()), status(&w, m));
        w.refresh(second.pfl);
        finish(&mut w, m, &[("ann", &ann), ("bob", &bob), ("cat", &cat), ("eve", &eve)]);
    }
}
