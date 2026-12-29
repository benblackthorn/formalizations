module

public import BHT1BHInput
public import BHT1OrdinaryIndex

public section

/- The two conclusions use exactly the same subgroups of the original
   phase-coordinate unitary group. The coefficient is quantified inside
   a family and before the anchor, not across distinct families. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure.Physical (Balanced)

variable {I : Type} [Fintype I] [DecidableEq I]
  {G : Type*} [Group G]

/-- Index laws at every anchor and a common sharp rate when the joint dimension is larger. -/
@[expose] def Conclusions (C : Subgroup G) (H : Matrix I I ℂ) (c g : ℕ) : Prop :=
  (∀ a : (∀ r : ℕ, Fin r → I), Indexed C H a) ∧
  (c < g → ∃ b : ℝ, 0 < b ∧ ∀ a : (∀ r : ℕ, Fin r → I), Sharp H a c g b)

end Butson.TensorScale.Literal
