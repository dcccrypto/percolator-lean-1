# one entry for each of the three functions of `climbEntry`
import re
s=open('LeanSVM/Verify/MeaningLoopTest.lean').read()
print('import LeanSVM.Verify.MeaningLoopTest\nnamespace SharedHand\nopen LeanSVM LeanSVM.Verify.MeaningLoopTest\n')
for f,a in (('climb','0 n'),('sink','n'),('halve','n')):
    print(f'def {f}Only (input : Ptr) : SolanaM Unit := do\n  let n ← loadU64 input\n  {f} input {a}\n')
print('end SharedHand')
