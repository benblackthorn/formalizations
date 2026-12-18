module

public import ConductorDescent.SmallNorm.TernaryJoin

/-!
# Comparisons for entries 1057 through 1219
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch1057To1080 : block 1057 23 = true := by decide +kernel

theorem batch1080To1109 : block 1080 29 = true := by decide +kernel

theorem batch1109To1136 : block 1109 27 = true := by decide +kernel

theorem batch1136To1151 : block 1136 15 = true := by decide +kernel

theorem batch1151To1176 : block 1151 25 = true := by decide +kernel

theorem batch1176To1197 : block 1176 21 = true := by decide +kernel

theorem batch1197To1220 : block 1197 23 = true := by decide +kernel

theorem batch1080To1136 : block 1080 56 = true :=
  @block_join 1080 29 27 batch1080To1109 batch1109To1136

theorem batch1057To1136 : block 1057 79 = true :=
  @block_join 1057 23 56 batch1057To1080 batch1080To1136

theorem batch1136To1176 : block 1136 40 = true :=
  @block_join 1136 15 25 batch1136To1151 batch1151To1176

theorem batch1176To1220 : block 1176 44 = true :=
  @block_join 1176 21 23 batch1176To1197 batch1197To1220

theorem batch1136To1220 : block 1136 84 = true :=
  @block_join 1136 40 44 batch1136To1176 batch1176To1220

theorem batch1057To1220 : block 1057 163 = true :=
  @block_join 1057 79 84 batch1057To1136 batch1136To1220

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
