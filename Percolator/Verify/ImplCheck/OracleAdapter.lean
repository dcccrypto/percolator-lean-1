import LeanSVM.Svm.Checker
import Percolator.OracleAdapter

#impl_check Percolator.Oracle Percolator.Oracle.Adapter.dispatch
  [Percolator.OracleAdapter, Percolator.Oracle.Compiled]
  shared [Percolator.Layout, Percolator.Oracle.Records, Percolator.Records]
