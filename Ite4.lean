import LeanSVM
import LeanSVM.Compiler.MeaningSame
set_option autoImplicit false
open LeanSVM
example (a b c d e n z : UInt64) (h1 : (if z = 0 then (((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)))) * ((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))))) else (((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)))) * ((((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))) * (((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d))))) + z) ≤ n) (h2 : ¬(((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e)))) * ((((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))) * (((a + b + c + e) * (a + b + c + e)) * ((a + b + c + e) * (a + b + c + e))))) ≤ n) (h3 : 5 ≤ a) (h4 : ¬4 ≤ a) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []
