# How large a cross-margin buffer makes gains pay at once

The cross-margin buffer is called `crossMarginBuffer` in the code.

From a MODEL, not a promise. A market pays a gain in full only if it can pay all gains it owes, from its pool of losers'
payments plus what its cross-margin buffer may lend. (It may pay a part from the pool before that. The model and its table count
full payment only.) A gain that is not paid yet still counts for opening, up to what its market
can pay now: `gain * min(funds, owed) / owed`. It never counts for a withdrawal.

Assumed: price moves of about 1% between two refreshes of a portfolio, 200 traders, 3 markets, money at 1.05 times the
initial margin, no fees or funding. Average of ten random seeds. "Order" is who the keeper refreshes first. "Counts" is
the share of a trader's worth that counts for opening right after their own refresh, while the keeper is still at work;
counting every gain in full would give 1.

| lendable cross-margin buffer / open interest | paid at once, random | counts, random | paid, winners first | counts, winners first |
|---|---|---|---|---|
| 0%    | 0.54 | 0.997 | 0.31 | 0.985 |
| 0.15% | 0.84 | 0.998 | 0.52 | 0.986 |
| 0.3%  | 0.92 | 0.999 | 0.64 | 0.987 |
| 0.5%  | 0.97 | 0.999 | 0.76 | 0.990 |
| 1%    | 0.99 | 1.000 | 0.91 | 0.995 |
| 1.5%  | 1.00 | 1.000 | 0.97 | 0.998 |
| 3%    | 1.00 | 1.000 | 1.00 | 1.000 |

Once the keeper has refreshed everybody, all of it counts, also without a cross-margin buffer.
Advice for traders: refresh your own positions in the same transaction, right before the trade. A gain that its market
can pay by then is paid, and counts in full. If it still waits, refresh the losers of that market first; anybody may.

Advice for keepers, and for traders' own bots: before a takeover, refresh the losers of the markets where that trader has
an unpaid gain, then the trader again. In the model, with a round after about 1% price movement, nobody was then taken
over whose money and unpaid gains covered all maintenance margins. The program does not ask for this order.

What counts is an estimate, nothing is set aside: several traders can count the same funds one after the other. Each of
their positions still has its maintenance margin locked from real money.

What the cross-margin buffer can lend is about `crossMarginBuffer * maxFrontBps / 10000` while nothing is lent. Gains are paid at once in any
order if it is at least the open interest times the price move since the losers were last refreshed.
