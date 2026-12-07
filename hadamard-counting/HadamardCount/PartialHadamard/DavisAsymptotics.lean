/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.DavisNormalization

/-!
# Remark 4.5: Davis's asymptotics for `H(t, n)`

Davis's Theorem 1.1 and Corollary 4.1, stated in his normalization as properties of a
count (`DavisExpansion`, `DavisUniform`), imply the same statements for `H(t, n)` in the
`t × n` normalization of Section 4.2. Both theorems take Davis's result as a hypothesis.
-/

public section

namespace HadamardCount.PartialHadamard

/-- Remark 4.5: Davis's Theorem 1.1 for `H` gives the expansion of `H(t, n) / A_{t,n}` for
`t × n` matrices with `4 ∣ n`. -/
theorem davis_expansion_normalized : DavisExpansionNormalized :=
  davisExpansionInColumns_of_davisExpansion partialHadamardCount

/-- Remark 4.5: Davis's Corollary 4.1 for `H` gives `H(t, n) / A_{t,n} → 1` uniformly in
`t ≥ 2` as `n / t³ → ∞`, for `t × n` matrices with `4 ∣ n`. -/
theorem davis_uniform_normalized : DavisUniformNormalized :=
  davisUniformInColumns_of_davisUniform partialHadamardCount

end HadamardCount.PartialHadamard
