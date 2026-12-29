module

public import RFT41CutRows
import Mathlib.Data.Fintype.BigOperators

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d)

/-- Ambient point associated to the primal coordinates of the patch. -/
noncomputable abbrev location (x : P.J → A) : Ambient E A := P.atCoords (P.x x)

/-- Inverse variables restricted to the retained labels. -/
abbrev oldInv (x : P.J → A) (i : Old d) := P.invs x i.val

/-- Logarithmic form of the arrangement after deleting the distinguished row. -/
noncomputable abbrev oldForm (hj : P.j ≠ d) (h : Old d → A) : E →ₗ[ℂ] A :=
  form (old L d) (oldW P d hj) h

/-- Deleted logarithmic form plus a multiple of the omitted form. -/
noncomputable abbrev adjusted (hj : P.j ≠ d) (h : Old d → A) (y : A) : E →ₗ[ℂ] A :=
  oldForm P d hj h + (L d).smulRight y

omit [FiniteDimensional ℂ E] in
theorem adjusted_apply (h : Old d → A) (y : A) (v : E) :
    adjusted P d hj h y v = oldForm P d hj h v + L d v • y := rfl

/-- Changing from the full to the old normalized weight affects
the surviving gauge coefficient only. -/
theorem adjusted_tangent (x : P.J → A) (k : P.K) :
    form L (direction P.j) (P.invs x) (P.b k) =
      adjusted P d hj (oldInv P d x) (P.invs x d) (P.b k) := by
  rw [adjusted_apply, oldForm, form_apply, form_apply,
    Fintype.sum_eq_add_sum_subtype_ne _ d, add_comm]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = (lower P d hj).j
    · subst i
      change (direction P.j P.j * L P.j (P.b k)) • P.invs x P.j =
        (oldW P d hj (lower P d hj).j * L P.j (P.b k)) • P.invs x P.j
      simp only [P.tangent, mul_zero, zero_smul]
    · have hn : i.val ≠ P.j := fun e => hi (Subtype.ext e)
      simp only [old, oldInv, oldW, direction, ite_eq_right hn, ite_eq_right hi]
  · rw [direction, ite_eq_right (Ne.symm hj), sub_zero, one_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
