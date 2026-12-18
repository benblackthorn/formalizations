module

public import ConductorDescent.SmallNorm.TernaryJoin

/-!
# Comparisons for entries 790 through 1056
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch790To841 : block 790 51 = true := by decide +kernel

theorem batch841To901 : block 841 60 = true := by decide +kernel

theorem batch901To956 : block 901 55 = true := by decide +kernel

theorem batch956To980 : block 956 24 = true := by decide +kernel

theorem batch980To1001 : block 980 21 = true := by decide +kernel

theorem batch1001To1031 : block 1001 30 = true := by decide +kernel

theorem batch1031To1057 : block 1031 26 = true := by decide +kernel

theorem batch841To956 : block 841 115 = true :=
  @block_join 841 60 55 batch841To901 batch901To956

theorem batch790To956 : block 790 166 = true :=
  @block_join 790 51 115 batch790To841 batch841To956

theorem batch956To1001 : block 956 45 = true :=
  @block_join 956 24 21 batch956To980 batch980To1001

theorem batch1001To1057 : block 1001 56 = true :=
  @block_join 1001 30 26 batch1001To1031 batch1031To1057

theorem batch956To1057 : block 956 101 = true :=
  @block_join 956 45 56 batch956To1001 batch1001To1057

theorem batch790To1057 : block 790 267 = true :=
  @block_join 790 166 101 batch790To956 batch956To1057

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
