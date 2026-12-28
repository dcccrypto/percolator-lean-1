import LeanSVM.Svm.Checker
import Percolator.IncentivesModule

#impl_check Percolator.Incentives Percolator.Incentives.entry
  [Percolator.IncentivesModule]
  shared [Percolator.Layout, Percolator.Records, Percolator.Incentives.Records, Percolator.Incentives.VaultReceipt,
    Percolator.Governance.Impl.Layout, Percolator.Insurance.Impl.Records, Percolator.Insurance.Impl.Layout]
