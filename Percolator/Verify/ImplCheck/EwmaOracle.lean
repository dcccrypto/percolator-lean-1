import LeanSVM.Svm.Checker
import Percolator.EwmaOracle

#impl_check Percolator.Oracle Percolator.EwmaOracle.dispatch
  [Percolator.EwmaOracle, Percolator.Oracle.Compiled]
  shared [Percolator.Core.Impl.Funding, Percolator.Core.Impl.Settle, Percolator.Layout, Percolator.Oracle.Records,
    Percolator.Records]
