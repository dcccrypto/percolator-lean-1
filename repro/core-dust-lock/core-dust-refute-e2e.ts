/**
 * Core-only repro + refutation probes (lane toly-dustlock-verify, derived from lean-risk-rootcause core-dust-lock-e2e.ts sha256 026ccdd3): an ADL-scaled dust leg on Toly's UNMODIFIED Core d8dee78
 * (hash-gated ELF, local surfpool), with NO RiskController and no companion program at all. Plain Core portfolios and
 * Core ops only (Trade op 11 signed by both owners, Liquidate, ClearDeadLeg, StartWindDown, Withdraw).
 *
 * Story: Alice is short 80 units against Lena's (market maker) portfolio. Lena hedges down to a 400-atom long; Dan holds a
 * 300-atom long against Eve. An outsider pair (mL long 40k / mS short 40k, mS thin) goes bankrupt on a +6% move; the buffer
 * covers it, Core ADLs the long side to ratio ~0.002 (still ACTIVE). In the same tx the outsider refills OI to maxOi.
 * Then: Lena's long (400 raw) and Dan's long (300 raw) have close cap 0. We try every Core way out.
 * Env: SOLANA_RPC_URL, V2_MANIFEST, HOME (funder = test-USDC mint authority), OUT_JSON.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { closeAccount, deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem, updateOracle, startWindDown, liquidate, depositBuffer, withdrawCollateral, clearDeadLeg } from "/Users/khubair/leanmig/work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "/Users/khubair/leanmig/work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "/Users/khubair/leanmig/work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "/Users/khubair/leanmig/work/percolator-cli-local/src/lean/abi.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = (id: string, detail: string) => { rows.push({ id, ok: null, detail }); console.log(`info ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function simOk(ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey)));
  return (await conn.simulateTransaction(tx)).value.err === null;
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function attempt(ixs: TransactionInstruction[], signers: Keypair[]) {
  try { await send(ixs, signers); return { landed: true, code: null as number | null }; }
  catch (e: any) { const code = errCode(e); if (code === null) console.log(`     (non-custom error: ${errText(e).slice(0, 200)})`); return { landed: false, code }; }
}
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  const a = await attempt(ixs, signers);
  check(id, !a.landed && a.code === code, `${why}: ${a.landed ? "LANDED" : "refused " + a.code} (want ${code})`); return a;
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  const a = await attempt(ixs, signers); check(id, a.landed, `${why}: ${a.landed ? "landed" : "REFUSED " + a.code}`); return a.landed;
}
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
const U = 1_000_000n;
const fx = (q: bigint) => `${q < 0n ? "-" : ""}${(q < 0n ? -q : q) / U}.${((q < 0n ? -q : q) % U).toString().padStart(6, "0")}`;
const closeCap = (raw: bigint, oi: bigint, R: bigint) => (R === 0n ? 0n : oi >= R ? raw : (raw * oi) / R);
type User = { kp: Keypair; pfl: PublicKey; tok: PublicKey };

async function main() {
  console.log(`core dust-lock e2e (NO RiskController): RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = process.env.UB_PINS ? JSON.parse(fs.readFileSync(process.env.UB_PINS, "utf8")).code.percolator : LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (pin gate: ${process.env.UB_PINS ? "TypedCertifiedCore at b3f23a9" : "d8dee78"})`);
  }
  const oracle = Keypair.generate(), feeSink = Keypair.generate();
  const tokFor = async (owner: PublicKey, amt = 0n) => { const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const MAXOI = 50_000n * U, M = 40_000n * U;
  const params = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 20n, maxOi: MAXOI, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const pb = marketParamsProblem(params as any); if (pb) throw new Error(`market params: ${pb}`);
  const mk = await newAcct(P, MARKET_SIZE); await send([mk.ix, createMarket(P, { dex: DEX, market: mk.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [mk.kp]);
  const MK = mk.kp.publicKey;
  const mkUser = async (cap: bigint): Promise<User> => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  const rf = (u: { pfl: PublicKey }) => refreshLeg(P, { dex: DEX, market: MK, portfolio: u.pfl });
  // Core Trade op 11, both owners sign. OPEN/CLOSE: `long`/`short` are the two legs; NETTED (mode 4): `long` = BUYER, `short` = SELLER (TL:173 -> K:1151).
  const tr = (long: User, short: User, qty: bigint, mode: number) => coreTrade(P, { dex: DEX, market: MK, longPortfolio: long.pfl, longOwner: long.kp.publicKey, shortPortfolio: short.pfl, shortOwner: short.kp.publicKey, mode, qty });
  const buy = (buyer: User, seller: User, qty: bigint) => tr(buyer, seller, qty, TRADE_MODE.NETTED);
  const legOf = async (pfl: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.sideName !== "flat" && l.rawBasis > 0n);
  const capOf = async (pfl: PublicKey) => { const m = parseMarket(await acct(MK)); const l = await legOf(pfl); if (!l) return 0n; const lg = l.sideName === "long"; return closeCap(l.rawBasis, lg ? m.oiLong : m.oiShort, lg ? m.rawBasisLong : m.rawBasisShort); };
  const legStr = async (u: User) => { const l = await legOf(u.pfl); return l ? `${l.sideName} raw ${l.rawBasis} cap ${await capOf(u.pfl)}` : "flat"; };
  const pf = async (u: User) => { const f = parsePortfolio(await acct(u.pfl)); return `capital ${fx(f.capital)} lockedMm ${fx(f.totalLockedMm)} totalIm ${fx(f.totalIm)} totalMm ${fx(f.totalMm)}`; };
  const fresh = async () => { const m = parseMarket(await acct(MK)); await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: m.markPrice })], [oracle]).catch(() => undefined); };
  const pushDir = async (target: bigint) => {
    let pushes = 0;
    for (let i = 0; i < 400; i++) {
      const m = parseMarket(await acct(MK)); if (m.markPrice === target) break;
      const up = target > m.markPrice; let landed = false;
      for (const bps of [20n, 10n]) {
        const step = (m.markPrice * bps) / 10_000n; let next = up ? m.markPrice + step : m.markPrice - step; if (up ? next > target : next < target) next = target;
        try { await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: next })], [oracle]); pushes++; landed = true; break; }
        catch (e: any) { const c = errCode(e); if (c !== 104 && c !== 126) throw e; }
      }
      if (!landed) await new Promise((r) => setTimeout(r, 250));
    }
    return pushes;
  };
  const wd = (u: User, amount: bigint) => { const w = withdrawCollateral(P, V, { portfolio: u.pfl, owner: u.kp.publicKey, destToken: u.tok, amount }); w.keys.push({ pubkey: MK, isSigner: false, isWritable: false }); return [rf(u), w]; };
  const maxWd = async (u: User) => { let lo = 0n, hi = parsePortfolio(await acct(u.pfl)).capital + 1n; while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if (await simOk(wd(u, mid), [u.kp])) lo = mid; else hi = mid; } return lo; };

  // ---------- honest setup ----------
  const lena = await mkUser(10_000n * U), alice = await mkUser(10_000n * U), carol = await mkUser(10_000n * U);
  const dan = await mkUser(100n * U), eve = await mkUser(100n * U), bea = await mkUser(10_000n * U), gina = await mkUser(100n * U), eve2 = await mkUser(100n * U);
  await expectLand("S1.alice-short-80-vs-lena", [tr(lena, alice, 80n * U, TRADE_MODE.OPEN)], [lena.kp, alice.kp], "Alice sells 80 units to Lena (Core OPEN): Lena long 80, Alice short 80");
  await expectLand("S1b.bea-short-20-vs-lena", [tr(lena, bea, 20n * U, TRADE_MODE.OPEN)], [lena.kp, bea.kp], "Bea sells 20 units to Lena (Core OPEN): Lena long 100");
  await expectLand("S2.lena-hedges-down", [buy(carol, lena, 100n * U - 400n)], [carol.kp, lena.kp], "Carol buys 100 units - 400 atoms from Lena (NETTED -> hand-off): Lena keeps a 400-atom long");
  await expectLand("S3.dan-long-300", [tr(dan, eve, 300n, TRADE_MODE.OPEN)], [dan.kp, eve.kp], "Dan buys 300 atoms from Eve (Core OPEN)");
  await expectLand("S3b.gina-long-1000", [tr(gina, eve2, 1000n, TRADE_MODE.OPEN)], [gina.kp, eve2.kp], "Gina buys 1000 atoms (= ADL_ONE/ADL_MIN raw) from Eve2 (Core OPEN)");
  const danAlt = await mkUser(100n * U), eve3 = await mkUser(100n * U);
  await expectLand("S3c.dan-alt-1000-raw-long", [tr(danAlt, eve3, 1000n, TRADE_MODE.OPEN)], [danAlt.kp, eve3.kp], "Dan's SECOND portfolio (non-dust, 1000 raw) goes long 1000 atoms against Eve3 before the ADL (refutation probe: self-cure)");
  info("S4.pre", `Lena ${await legStr(lena)}; Alice ${await legStr(alice)}; Carol ${await legStr(carol)}; Dan ${await legStr(dan)}; Eve ${await legStr(eve)}`);

  // ---------- outsider: thin P2P pair, natural +6% move, bankrupt liquidation (ADL) + refill to maxOi in ONE tx ----------
  const mL = await mkUser(1_000_000n * U), mS = await mkUser(300_000n * U), mA = await mkUser(1_000_000n * U), mB = await mkUser(1_000_000n * U);
  await expectLand("O1.outsider-pair", [tr(mL, mS, M, TRADE_MODE.OPEN)], [mL.kp, mS.kp], `outsider P2P pair ${fx(M)} (mL long / mS short)`);
  { const f = parsePortfolio(await acct(mS.pfl)); let a = f.capital + f.totalLockedMm - f.totalIm - 1n * U; if (a > f.capital) a = f.capital; if (a > 0n) await send(wd(mS, a), [mS.kp]); info("O1b.thin", `mS withdrew ${fx(a)} down to Core IM + 1 USDC`); }
  const BUF = 41_000n * U; const donor = await tokFor(funder.publicKey, BUF), liqTok = await tokFor(funder.publicKey);
  await send([depositBuffer(P, V, { market: MK, depositor: funder.publicKey, sourceToken: donor, amount: BUF })], []);
  const m0 = parseMarket(await acct(MK)); const pushes = await pushDir((m0.markPrice * 106n) / 100n);
  info("O2.oracle", `mark ${m0.markPrice} -> ${parseMarket(await acct(MK)).markPrice} in ${pushes} clamp-legal oracle updates (a natural move; the outsider signs none)`);
  const m1 = parseMarket(await acct(MK)); const pump = MAXOI - (m1.oiLong - M);
  const at = await attempt([liquidate(P, V, { market: MK, portfolio: mS.pfl, liquidatorToken: liqTok, mode: 0 }), tr(mA, mB, pump, TRADE_MODE.OPEN)], [mA.kp, mB.kp]);
  info("O3.liq+refill-one-tx", `ONE tx [Liquidate mS mode 0 (bankrupt -> ADL), outsider OPEN ${fx(pump)}]: ${at.landed ? "landed" : "refused " + at.code}`);
  if (!at.landed) {
    await expectLand("O3a.liquidate", [liquidate(P, V, { market: MK, portfolio: mS.pfl, liquidatorToken: liqTok, mode: 0 })], [], "fallback: Liquidate mS mode 0");
    await fresh(); const mm = parseMarket(await acct(MK)); await expectLand("O3b.refill", [tr(mA, mB, MAXOI - mm.oiLong, TRADE_MODE.OPEN)], [mA.kp, mB.kp], "fallback: refill to maxOi");
  }
  await fresh();
  const m = parseMarket(await acct(MK));
  const lenaCap = await capOf(lena.pfl), danCap = await capOf(dan.pfl), aliceCap = await capOf(alice.pfl);
  check("O4.state", m.status === 0 && m.oiLong === MAXOI && m.oiShort === MAXOI && lenaCap === 0n && danCap === 0n && (await legOf(lena.pfl)) !== undefined && (await legOf(dan.pfl)) !== undefined && aliceCap > 0n,
    `status ${m.status} (0 = ACTIVE); oiLong ${m.oiLong} oiShort ${m.oiShort} maxOi ${MAXOI}; long ratio oi/raw ${Number(m.oiLong) / Number(m.rawBasisLong)}; Lena ${await legStr(lena)}; Dan ${await legStr(dan)}; Alice ${await legStr(alice)}; Carol ${await legStr(carol)}; mark ${m.markPrice}`);

  // ---------- (A) Alice: her counterparty's leg is Core dust ----------
  await expectFail("A1.alice-buys-all-from-lena", [rf(alice), rf(lena), buy(alice, lena, aliceCap)], [alice.kp, lena.kp], 121, "Alice buys back her whole short from Lena (NETTED): mode 1 part is 0 (Lena cap 0), mode 3 hand-off into Lena's LONG leg (K:1082)");
  await expectFail("A2.alice-buys-1-from-lena", [rf(alice), rf(lena), buy(alice, lena, 1n)], [alice.kp, lena.kp], 121, "Alice buys 1 atom from Lena (NETTED)");
  await expectFail("A3.close-mode1-1", [rf(alice), rf(lena), tr(lena, alice, 1n, TRADE_MODE.CLOSE)], [alice.kp, lena.kp], 103, "Core CLOSE (mode 1) Lena/Alice 1 atom: qty <= Lena's close cap 0 fails (K:893)");
  const frank = await mkUser(1_000n * U);
  await expectFail("A4.lena-cannot-sell-to-anyone", [rf(lena), buy(frank, lena, 1n)], [frank.kp, lena.kp], 121, "a fresh trader Frank buys 1 atom from Lena: mode 0 needs Lena flat/short (K:964): Lena can no longer sell at all");
  await expectFail("A5.clear-dead-leg-lena", [clearDeadLeg(P, { dex: DEX, market: MK, portfolio: lena.pfl })], [], 118, "Core ClearDeadLeg on Lena's dust leg (ACTIVE needs side oi 0, K:499)");
  await expectFail("A6.liquidate-lena", [rf(lena), liquidate(P, V, { market: MK, portfolio: lena.pfl, liquidatorToken: liqTok, mode: 0 })], [], 116, "Core Liquidate Lena (healthy)");
  await expectFail("A7.start-wind-down", [startWindDown(P, { market: MK })], [], 105, "Core StartWindDown (oracle fresh)");
  const alice2 = await mkUser(1_000n * U);
  await expectFail("A8.alice-opens-hedge", [rf(alice), tr(alice2, alice, 1n, TRADE_MODE.OPEN)], [alice2.kp, alice.kp], 114, "Alice opens a 1-atom long in her own second portfolio against her short (OPEN): maxOi (K:977)");
  const ho = await attempt([rf(alice), buy(alice, alice2, 1n)], [alice.kp, alice2.kp]);
  info("A9.alice-moves-1-atom-to-own-second", `Alice hands 1 atom of her short to her own second portfolio (NETTED -> mode 3): ${ho.landed ? "landed" : "refused " + ho.code}; Alice2 now ${await legStr(alice2)}: exposure moved, not closed`);
  await expectFail("A10.lena-wants-to-buy-cure", [rf(lena), tr(lena, frank, 1000n, TRADE_MODE.OPEN)], [lena.kp, frank.kp], 114, "Lena herself tries to grow her long by 1000 atoms against Frank (OPEN): maxOi (K:977)");

  // ---------- (D) Dan: his own leg is Core dust ----------
  await expectFail("D1.dan-sells-all-to-eve", [rf(dan), rf(eve), buy(eve, dan, 300n)], [eve.kp, dan.kp], 121, "Dan sells his 300 atoms back to Eve (short): mode 1 part 0 (Dan cap 0), mode 3 hand-off of Eve's short into Dan's LONG (K:1082)");
  await expectFail("D2.dan-close-mode1", [rf(dan), rf(eve), tr(dan, eve, 1n, TRADE_MODE.CLOSE)], [dan.kp, eve.kp], 103, "Core CLOSE (mode 1) Dan/Eve 1 atom (K:893)");
  await expectFail("D3.dan-sells-to-fresh", [rf(dan), buy(frank, dan, 1n)], [frank.kp, dan.kp], 121, "Dan sells 1 atom to Frank (flat): mode 0 needs Dan flat/short (K:964)");
  await expectFail("D4.dan-grows", [rf(dan), tr(dan, frank, 1000n, TRADE_MODE.OPEN)], [dan.kp, frank.kp], 114, "Dan buys 1000 more atoms to make the leg closeable (OPEN): maxOi (K:977)");
  await expectFail("D5.clear-dead-leg-dan", [clearDeadLeg(P, { dex: DEX, market: MK, portfolio: dan.pfl })], [], 118, "Core ClearDeadLeg on Dan's leg (K:499)");
  await expectFail("D6.liquidate-dan", [rf(dan), liquidate(P, V, { market: MK, portfolio: dan.pfl, liquidatorToken: liqTok, mode: 0 })], [], 116, "Core Liquidate Dan (healthy)");
  const dmax = await maxWd(dan); await send(wd(dan, dmax), [dan.kp]);
  const df = parsePortfolio(await acct(dan.pfl));
  check("D7.dan-collateral-locked", df.capital + df.totalLockedMm > 0n && df.totalIm >= params.minMm, `Dan withdrew the max ${fx(dmax)}; left in Core: ${await pf(dan)}; his leg ${await legStr(dan)} (effective <= 1 atom = ${fx(m.markPrice / U)} USDC of notional) keeps minMm ${fx(params.minMm)} as margin, with no Core op to release it while the side has OI`);

  // ---------- (R) refutation probes: any other Core route that frees a cap-0 leg without a third party? ----------
  { const a2 = await attempt([closeAccount(P, { account: dan.pfl, authority: dan.kp.publicKey, destination: funder.publicKey })], [dan.kp]); check("R1.close-account-dan", !a2.landed && a2.code === 119, `CloseAccount on Dan's portfolio (needs capital 0, totalMm 0, all legs flat): ${a2.landed ? "LANDED" : "refused " + a2.code} (want 119 nonzeroState)`); }
  { const a3 = await attempt([rf(dan)], []); const still = await legOf(dan.pfl); check("R2.refresh-leg-dan", a3.landed && still !== undefined, `RefreshLeg on Dan: ${a3.landed ? "landed" : "refused " + a3.code}; leg still there: ${await legStr(dan)} (RefreshLeg only settles; freeLegIfEmpty needs raw 0)`); }
  { const a4 = await attempt([rf(dan), clearDeadLeg(P, { dex: DEX, market: MK, portfolio: dan.pfl })], [], ); check("R3.clear-after-refresh", !a4.landed && a4.code === 118, `refresh + ClearDeadLeg Dan in one tx: ${a4.landed ? "LANDED" : "refused " + a4.code} (want 118)`); }
  { const sw = await attempt([rf(dan), buy(danAlt, dan, 1n)], [danAlt.kp, dan.kp]); check("R4.dan-sells-1-atom-to-own-long", !sw.landed, `Dan (cap 0) sells 1 atom to his own non-dust long portfolio (hand-off mode 2, seller cap 0): ${sw.landed ? "LANDED" : "refused " + sw.code} (seller qty <= cap fails)`); }
  { const c = await attempt([rf(danAlt), rf(dan), buy(dan, danAlt, 1n)], [danAlt.kp, dan.kp]); info("R5.self-cure-with-own-spare-long", `Dan's second portfolio (non-dust long, ${c.landed ? "" : "REFUSED " + c.code}) hands 1 atom into Dan's dust leg (mode 2, OI unchanged): ${c.landed ? "landed" : "refused"}; Dan now ${await legStr(dan)}`);
    if (c.landed) { const e = await attempt([rf(dan), rf(danAlt), buy(danAlt, dan, await capOf(dan.pfl))], [danAlt.kp, dan.kp]); info("R5b.dan-exits-after-self-cure", `Dan hands his whole leg to his second portfolio: ${e.landed ? "landed" : "refused " + e.code}; Dan ${await legStr(dan)}; second portfolio ${await legStr(danAlt)} (the exposure moved to the non-dust portfolio, which can close with any willing short)`); } }

  // ---------- (B) design (b) mechanism on the same Core state: exit INTO a same-side book, never against the opposite side ----------
  const lenaS = await mkUser(1_000n * U), lenaL2 = await mkUser(100n * U);
  const beaCap = await capOf(bea.pfl); const oi0 = parseMarket(await acct(MK)).oiLong;
  const b1 = await expectLand("B1.bea-exits-into-same-side-book", [rf(bea), buy(bea, lenaS, beaCap)], [bea.kp, lenaS.kp], `Bea (short ${fx(beaCap)}, counterparty Lena is dust) hands her whole short (qty = close cap) into Lena's FLAT short book (NETTED -> mode 3, OI-invariant)`);
  if (b1) { const mm = parseMarket(await acct(MK)); check("B1b.bea-flat-oi-unchanged", (await legOf(bea.pfl)) === undefined && mm.oiLong === oi0 && mm.oiLong === MAXOI, `Bea ${await legStr(bea)}; oiLong ${oi0} -> ${mm.oiLong} (maxOi ${MAXOI}); Lena's short book ${await legStr(lenaS)} (${await pf(lenaS)})`); }
  const nb = await attempt([rf(lena), rf(lenaS), tr(lena, lenaS, 1n, TRADE_MODE.CLOSE)], [lena.kp, lenaS.kp]);
  info("B2.netting-books", `Lena nets her long book (dust) against her short book (CLOSE 1 atom): ${nb.landed ? "landed" : "refused " + nb.code} (harmless: the dust is < 1 atom; the books carry the hedge gross)`);
  const gCap = await capOf(gina.pfl);
  check("B3.gina-1000-raw-not-dust", gCap >= 1n, `Gina's 1000-raw long after the same ADL: ${await legStr(gina)} (Dan's 300-raw long: ${await legStr(dan)}); ADL floor raw <= 1000*oi (TypedAdlSafety:49) => cap >= floor(raw/1000)`);
  await expectLand("B4.gina-exits-into-long-book", [rf(gina), buy(lenaL2, gina, gCap)], [lenaL2.kp, gina.kp], `Gina hands her whole long (cap ${gCap}) into a flat long book (NETTED -> mode 2)`);
  check("B4b.gina-flat", (await legOf(gina.pfl)) === undefined, `Gina ${await legStr(gina)}; long book ${await legStr(lenaL2)}`);

  // ---------- controls: a THIRD PARTY's cooperation is the only cure ----------
  const c1 = await attempt([rf(alice), rf(mA), tr(mA, alice, 1n * U, TRADE_MODE.CLOSE)], [mA.kp, alice.kp]);
  info("K1.control-cooperating-long-holder", `outsider mA (non-dust long) agrees to a bilateral CLOSE of 1 unit with Alice: ${c1.landed ? "landed" : "refused " + c1.code} (needs mA's signature)`);
  const c2 = await attempt([rf(carol), rf(lena), buy(lena, carol, 1n)], [lena.kp, carol.kp]);
  info("K2.control-third-party-cure", `Carol (non-dust long) hands 1 atom into Lena's long (NETTED -> mode 2, OI unchanged): ${c2.landed ? "landed" : "refused " + c2.code}; Lena now ${await legStr(lena)}`);
  if (c2.landed) await expectLand("K3.alice-exits-after-cure", [rf(alice), rf(lena), buy(alice, lena, await capOf(alice.pfl))], [alice.kp, lena.kp], "after Carol's 1-atom cure, Alice buys back her whole short from Lena (mode 1 + mode 3, OI does not grow)");
  const ok = rows.filter((r) => r.ok === false).length === 0;
  console.log(`\nCORE DUST LOCK E2E: ${rows.filter((r) => r.ok).length} ok / ${rows.filter((r) => r.ok === false).length} FAIL / ${rows.filter((r) => r.ok === null).length} info`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  process.exit(ok ? 0 : 1);
}
main().catch((e) => { console.error("FATAL", errText(e)); process.exit(2); });
