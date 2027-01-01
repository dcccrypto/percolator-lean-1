# the four lean-svm commits that are compared, and the nine programs (module entry short-name)
PERC=01a93dd3
declare -A REV=(
  [pin]=7f545795dafe1424c436162726da5c09634775c0
  [before]=3346cb26e24216578281e84b6567c3dc219825f7
  [after]=bd08b88529a5238d7c0fa2c015c5d62278d2cd41
  [main]=ec4f3734281df65f949f94ce5dfb5b9945a4add7
)
PROGRAMS="Percolator.Core.Program Percolator.Core.program core
Percolator.PropAmm Percolator.PropAmm.entry propamm
Percolator.OracleAdapter Percolator.Oracle.Adapter.dispatch adapter
Percolator.RewardModule Percolator.Reward.Handlers.dispatch reward
Percolator.BufferPoolsModule Percolator.BufferPoolsModule.dispatch pools
Percolator.LimitBook Percolator.LimitBook.entry limitbook
Percolator.EwmaOracle Percolator.EwmaOracle.dispatch ewma
Percolator.GovernanceModule Percolator.GovernanceModule.dispatch governance
Percolator.IncentivesModule Percolator.Incentives.entry incentives"
BIN=.lake/packages/lean-svm/.lake/build/bin/lean-svm
