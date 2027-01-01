import LeanSVM
import LeanSVM.Compiler.MeaningSame
set_option autoImplicit false
open LeanSVM
example (a b c d e n v w : UInt64) (value : (((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)))) * ((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))))) = v) (value : (((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e)))) * ((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))))) = w) (h1 : v ≤ n) (h2 : ¬w ≤ n) (h3 : 5 ≤ a) (h4 : ¬4 ≤ a) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []
