module

public import ConductorDescent.SmallNorm.TernaryJoin

/-!
# Comparisons for entries 1326 through 1479
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch1326To1333 : block 1326 7 = true := by decide +kernel

theorem batch1333To1353 : block 1333 20 = true := by decide +kernel

theorem batch1353To1379 : block 1353 26 = true := by decide +kernel

theorem batch1379To1425 : block 1379 46 = true := by decide +kernel

theorem batch1425To1480 : block 1425 55 = true := by decide +kernel

theorem batch1326To1353 : block 1326 27 = true :=
  @block_join 1326 7 20 batch1326To1333 batch1333To1353

theorem batch1379To1480 : block 1379 101 = true :=
  @block_join 1379 46 55 batch1379To1425 batch1425To1480

theorem batch1353To1480 : block 1353 127 = true :=
  @block_join 1353 26 101 batch1353To1379 batch1379To1480

theorem batch1326To1480 : block 1326 154 = true :=
  @block_join 1326 27 127 batch1326To1353 batch1353To1480

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
