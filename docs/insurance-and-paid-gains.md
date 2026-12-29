# How much insurance makes gains pay at once

From a MODEL, not a promise. A market pays a gain in full only if it can pay all gains it owes, from its pool of losers'
payments plus what its insurance may lend. (It may pay a part from the pool before that. The model and its table count
full payment only.) A gain that is not paid yet counts neither for opening nor for a
withdrawal.

Assumed: price moves of about 1% between two refreshes of a portfolio, 200 traders, 3 markets, money at 1.05 times the
initial margin, no fees or funding. Average of ten random seeds. "First" is who the keeper refreshes first.

| lendable insurance / open interest | paid at once, random order | paid at once, winners first |
|---|---|---|
| 0%    | 0.54 | 0.31 |
| 0.15% | 0.84 | 0.52 |
| 0.3%  | 0.92 | 0.64 |
| 0.5%  | 0.97 | 0.76 |
| 1%    | 0.99 | 0.91 |
| 1.5%  | 1.00 | 0.97 |
| 3%    | 1.00 | 1.00 |

Once the keeper has refreshed all losers, the market can pay every gain, also without insurance. The winner's next
refresh pays it.
Advice for traders: refresh your own positions in the same transaction, right before the trade. A gain that its market
can pay by then is paid, and counts in full. If it still waits, refresh the losers of that market first; anybody may.

Advice for keepers, and for traders' own bots: before a takeover, refresh the losers of the markets where that trader has
an unpaid gain, then the trader again. In the model, with a round after about 1% price movement, nobody was then taken
over whose money and unpaid gains covered all maintenance margins. The program does not ask for this order.

Lendable insurance is about `insurance * maxFrontBps / 10000` while nothing is lent. Gains are paid at once in any
order if it is at least the open interest times the price move since the losers were last refreshed.
