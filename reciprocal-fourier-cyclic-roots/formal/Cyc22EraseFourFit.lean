module

public import Cyc22EraseFourForward
public import Cyc22EraseSquareCap
public import Cyc22NonfitPhysicalGeometry

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.Rect.Grading
open Cyc22.Rect.Grading.Over
open Cyc22.Rect.Grading.Regular
open Cyc22.GapTwo.LocalRoute

attribute [local irreducible] rankTen roster

private theorem extrema (a b : ℕ) : max a b + min a b = a + b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.add_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- Both shores are read on false then true, independently of either majority. -/
theorem layer_read (A : Finset G) :
    high A + minoritySize A = A.card ∧ low A = minoritySize A ∧ shared A = doubled A := by
  have h := read_form false (Split.layer A false) (Split.layer A true)
  rw [render A] at h
  refine ⟨?_, h.2.1, h.2.2⟩
  rw [h.1, Split.split_card A]
  exact extrema _ _

/-- The wider shore has (high,shared)=(6,1), the narrower (7,3).
Thus the two cross tests are 6+3≤11 and 7+1≤11, in the supplied order. -/
theorem fit (a : Code) : fitsBoth (emit a) := by
  rcases a with ⟨o, r, k, s, w, g, j⟩
  obtain ⟨cw, mw, dw⟩ := wide_sizes r s w
  obtain ⟨cn, mn, dn⟩ := narrow_sizes k s g j
  obtain ⟨hw, _, sw⟩ := layer_read (wider r s w)
  obtain ⟨hn, _, sn⟩ := layer_read (narrower k s g j)
  rw [cw, mw] at hw
  rw [cn, mn] at hn
  have ew : high (wider r s w) = 6 :=
    Nat.add_right_cancel (show high (wider r s w) + 5 = 6 + 5 from hw)
  have en : high (narrower k s g j) = 7 :=
    Nat.add_right_cancel (show high (narrower k s g j) + 4 = 7 + 4 from hn)
  rw [dw] at sw
  rw [dn] at sn
  cases o <;> simp [fitsBoth, emit, orient, cw, cn, ew, en, sw, sn]

variable {q : ℂ}

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
