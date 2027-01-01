import LeanSVM
import LeanSVM.Compiler.MeaningSame
set_option autoImplicit false
open LeanSVM

example (a b c d e n : UInt64) (h1 : ((((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)))) * ((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))))) * (((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)))) * ((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)))))) ≤ n) (h2 : ¬((((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e)))) * ((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))))) * (((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e)))) * ((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e)))))) ≤ n) (h3 : 5 ≤ a) (h4 : ¬4 ≤ a) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []
