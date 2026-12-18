module

public import ConductorDescent.SmallNorm.TernaryJoin

/-!
# Comparisons for entries 0 through 400
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch0To60 : block 0 60 = true := by decide +kernel

theorem batch60To120 : block 60 60 = true := by decide +kernel

theorem batch120To180 : block 120 60 = true := by decide +kernel

theorem batch180To233 : block 180 53 = true := by decide +kernel

theorem batch233To287 : block 233 54 = true := by decide +kernel

theorem batch287To344 : block 287 57 = true := by decide +kernel

theorem batch344To401 : block 344 57 = true := by decide +kernel

theorem batch60To180 : block 60 120 = true :=
  @block_join 60 60 60 batch60To120 batch120To180

theorem batch0To180 : block 0 180 = true :=
  @block_join 0 60 120 batch0To60 batch60To180

theorem batch180To287 : block 180 107 = true :=
  @block_join 180 53 54 batch180To233 batch233To287

theorem batch287To401 : block 287 114 = true :=
  @block_join 287 57 57 batch287To344 batch344To401

theorem batch180To401 : block 180 221 = true :=
  @block_join 180 107 114 batch180To287 batch287To401

theorem batch0To401 : block 0 401 = true :=
  @block_join 0 180 221 batch0To180 batch180To401

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
