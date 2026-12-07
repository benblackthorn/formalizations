-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace Commons.LinearAlgebra.Independence

/-- Over a semiring, a family in a submodule is linearly independent whenever its
image in the ambient module is linearly independent. Apply `LinearIndependent.of_comp`
to the submodule inclusion. -/
theorem linearIndependent_of_ambient {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (P : Submodule R M) {ι : Type*} (v : ι → P)
    (h : LinearIndependent R (fun i : ι => ((v i : P) : M))) : LinearIndependent R v := by
  -- The ambient family is the image of `v` under the R-linear inclusion
  -- `P.subtype : P →ₗ[R] M` (the coercion `↑(v i)` is defeq to `P.subtype (v i)`).
  -- `LinearIndependent.of_comp` states that if the image of a family under a linear map is
  -- linearly independent, then so is the original family.
  exact LinearIndependent.of_comp P.subtype h

end Commons.LinearAlgebra.Independence
