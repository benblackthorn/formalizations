module

public import Cyc22GapTwoRectLawGeometry
public import Cyc22GapTwoSurveyGeometry
public import Cyc22RectKeyGeometry

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Parity label and residue key indexing a rectangular row. -/
abbrev Tag := Bool × Key

/-- Disjoint union of the two labelled sets of rows. -/
@[expose] def rows (X Y : Finset Key) : Finset Tag :=
  X.image (fun x => (false,x)) ∪ Y.image (fun y => (true,y))

/-- No identification of different bits at a repeated key. -/
theorem rows_split {K : Type} [Field K] (X Y : Finset Key) (f : Tag → K) :
    (∑ t ∈ rows X Y, f t) = (∑ x ∈ X, f (false,x)) + ∑ y ∈ Y, f (true,y) := by
  have d : Disjoint (X.image (fun x => (false,x))) (Y.image (fun y => (true,y))) := by
    apply Finset.disjoint_left.mpr
    intro p h k
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨y,_,e⟩ := Finset.mem_image.mp k
    cases e
  rw [rows,Finset.sum_union d]
  apply congrArg₂ (·+·)
  · rw [Finset.sum_image]
    intro x _ y _ e
    exact congrArg Prod.snd e
  · rw [Finset.sum_image]
    intro x _ y _ e
    exact congrArg Prod.snd e

/-- Sign change only when both parity labels are true. -/
@[expose] def tint {K : Type} [Neg K] (b c : Bool) (z : K) : K :=
  if b then (if c then -z else z) else z

/-- The selected frequency-key set depends on the actual column bit.
We never request the tenth divided digit. -/
abbrev Read (M N : Finset Key) :=
  {p : Bool × ℕ // p.2 < (if p.1 then N else M).card ∧ p.2 < 10}

/-- Signed factorial-normalized monomial in the lower matrix. -/
@[expose] def lower (M N : Finset Key) (i : Tag) (j : Read M N) : Key :=
  tint i.1 j.val.1 (i.2 ^ j.val.2 / fact j.val.2)

/-- Unnormalized power sum of input coefficients on a subset. -/
@[expose] def moments := @Cyc22.Shared93.Dual.moment

end Cyc22.Rect
