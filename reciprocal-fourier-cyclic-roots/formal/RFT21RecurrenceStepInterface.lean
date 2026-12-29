module

public import RFT21RecurrenceLinearInterface
public import RFT21ParameterFibreInterface
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card

public section

/- At a nonloop/noncoloop outside the anchor we use the original
   m marks twice and retain two base letters S,b. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Data for deleting or contracting a nonloop and noncoloop with admissible weights. -/
structure Step (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Subspace defining the current recurrence step. -/
  V : Submodule ℂ (ι → ℂ)
  /-- Index of the normalized coordinate. -/
  o : ι
  /-- Index to delete or contract. -/
  e : ι
  /-- Initial complex weights of the recurrence. -/
  w : ι → ℂ
  ne : e ≠ o
  col : spike e ∉ V
  live : ∃ v : V, v.val e ≠ 0
  ok : Admissible w

/-- Two parameter variables and two copies of the coordinate labels. -/
abbrev Vars (ι : Type) := Bool ⊕ (ι ⊕ ι)
/-- One distinguished equation and two equations per coordinate. -/
abbrev Rules (ι : Type) := Unit ⊕ (ι ⊕ ι)
/-- Complex polynomial ring for the deletion recurrence. -/
abbrev RawRing (ι : Type) := MvPolynomial (Vars ι) ℂ

theorem height (ι : Type) [Fintype ι] :
    Fintype.card (Vars ι) = Fintype.card (Rules ι) + 1 := by
  simp only [Vars, Rules, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; ring

variable {R : Type} [CommRing R] [Algebra ℂ R]
/-- Interpolation parameter read from a variable assignment. -/
abbrev s (t : Vars ι → R) := t (.inl false)
/-- Inverse variable read from the same assignment. -/
abbrev b (t : Vars ι → R) := t (.inl true)
/-- Primal coordinate indexed by the left copy. -/
abbrev l (t : Vars ι → R) (i : ι) := t (.inr (.inl i))
/-- Dual coordinate indexed by the right copy. -/
abbrev r (t : Vars ι → R) (i : ι) := t (.inr (.inr i))

namespace Step
variable (D : Step ι)

/-- Localized base algebra of the current parameter line. -/
abbrev A := Parameter.Base D.o D.e D.w
/-- Parameter in the localized base algebra. -/
abbrev S : D.A := Parameter.S D.o D.e D.w
/-- Inverse of the required product in the base algebra. -/
abbrev inv : D.A := Parameter.Bslot D.o D.e D.w
/-- Weights at a point of the segment. -/
abbrev u (v : R) := segment D.o D.e D.w v
/-- Product of subset sums to invert at that point. -/
abbrev den (v : R) := Parameter.product D.o D.e D.w v

/-- An assignment satisfying the inverse, linear, anchor and product conditions. -/
structure Solution (D : Step ι) (t : Vars ι → R) : Prop where
  door : b t * D.den (s t) = 1
  lin : LinearRows D.V (l t) (r t)
  anchor : l t D.o = 1
  pairs : ∀ i, l t i * r t i = D.u (s t) i

/-- Inverse equation, mixed linear equations and the anchored product equations. -/
@[expose] def row (t : Vars ι → R) : Rules ι → R
  | .inl _ => b t * D.den (s t) - 1
  | .inr (.inl i) => mixed (packing D.V) (l t) (r t) i
  | .inr (.inr i) =>
    if i = D.o then l t D.o - 1 else l t i * r t i - D.u (s t) i

theorem system (t : Vars ι → R) : (∀ i, D.row t i = 0) ↔ Solution D t := by
  constructor
  · intro h
    have lin := (mixed_iff (packing D.V) (l t) (r t)).mp (fun i => h (.inr (.inl i)))
    refine ⟨sub_eq_zero.mp (h (.inl ())),lin,?_,?_⟩
    · have a := h (.inr (.inr D.o))
      rwa [row,ite_eq_left rfl,sub_eq_zero] at a
    · apply recover_anchor D.o lin (segment_total D.ok D.o D.e (s t))
      intro i hi
      have z := h (.inr (.inr i))
      rwa [row,ite_eq_right hi,sub_eq_zero] at z
  · intro h i
    rcases i with _ | (i|i)
    · exact sub_eq_zero.mpr h.door
    · exact (mixed_iff (packing D.V) _ _).mpr h.lin i
    · by_cases p : i = D.o
      · rw [row,ite_eq_left p,h.anchor,sub_self]
      · rw [row,ite_eq_right p,h.pairs,sub_self]

end Step
end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
