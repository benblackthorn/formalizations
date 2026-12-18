module

public import ConductorDescent.SmallNorm.TernaryJoin

/-!
# Comparisons for entries 1220 through 1325
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch1220To1240 : block 1220 20 = true := by decide +kernel

theorem batch1240To1252 : block 1240 12 = true := by decide +kernel

theorem batch1252To1268 : block 1252 16 = true := by decide +kernel

theorem batch1268To1281 : block 1268 13 = true := by decide +kernel

theorem batch1281To1298 : block 1281 17 = true := by decide +kernel

theorem batch1298To1309 : block 1298 11 = true := by decide +kernel

theorem batch1309To1326 : block 1309 17 = true := by decide +kernel

theorem batch1240To1268 : block 1240 28 = true :=
  @block_join 1240 12 16 batch1240To1252 batch1252To1268

theorem batch1220To1268 : block 1220 48 = true :=
  @block_join 1220 20 28 batch1220To1240 batch1240To1268

theorem batch1268To1298 : block 1268 30 = true :=
  @block_join 1268 13 17 batch1268To1281 batch1281To1298

theorem batch1298To1326 : block 1298 28 = true :=
  @block_join 1298 11 17 batch1298To1309 batch1309To1326

theorem batch1268To1326 : block 1268 58 = true :=
  @block_join 1268 30 28 batch1268To1298 batch1298To1326

theorem batch1220To1326 : block 1220 106 = true :=
  @block_join 1220 48 58 batch1220To1268 batch1268To1326

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
