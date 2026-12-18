module

public import ConductorDescent.SmallNorm.TernaryJoin

/-!
# Comparisons for entries 401 through 789
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch401To449 : block 401 48 = true := by decide +kernel

theorem batch449To501 : block 449 52 = true := by decide +kernel

theorem batch501To557 : block 501 56 = true := by decide +kernel

theorem batch557To615 : block 557 58 = true := by decide +kernel

theorem batch615To670 : block 615 55 = true := by decide +kernel

theorem batch670To730 : block 670 60 = true := by decide +kernel

theorem batch730To790 : block 730 60 = true := by decide +kernel

theorem batch449To557 : block 449 108 = true :=
  @block_join 449 52 56 batch449To501 batch501To557

theorem batch401To557 : block 401 156 = true :=
  @block_join 401 48 108 batch401To449 batch449To557

theorem batch557To670 : block 557 113 = true :=
  @block_join 557 58 55 batch557To615 batch615To670

theorem batch670To790 : block 670 120 = true :=
  @block_join 670 60 60 batch670To730 batch730To790

theorem batch557To790 : block 557 233 = true :=
  @block_join 557 113 120 batch557To670 batch670To790

theorem batch401To790 : block 401 389 = true :=
  @block_join 401 156 233 batch401To557 batch557To790

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
