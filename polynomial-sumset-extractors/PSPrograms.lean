module

public import PolynomialSums

/-! The labelled edge taken by an input. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

namespace Program

variable {n s : ℕ} (P : Program n s)

/-- Input `x` takes the branch labeled `a` at `u`. The two labels distinguish
branches even when both lead to the same vertex. -/
@[expose] def Traverses (u : Fin s) (a : F) (x : V n) : Prop :=
  (∃ i : ℕ, (P.step x)^[i] P.root = .inl u) ∧ P.query u x = a

end Program
end PolynomialSums
