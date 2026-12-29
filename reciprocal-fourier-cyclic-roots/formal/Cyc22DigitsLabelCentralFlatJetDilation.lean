module

public import Cyc22DigitsLabelCentralFlatJetScale
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Nonzero normal realizing the specified column set and bin. -/
abbrev CProof (y : Labels) (A : Keys) (j : ℕ) : Prop :=
  ∃ r, normal y r ≠ 0 ∧ normalSet y r = A ∧ columnBill y r = (j,1)

/-- Nonzero chord realizing the given row set, bin and bracket flag. -/
abbrev RProof (y : Labels) (A : Keys) (j : ℕ) (m : Bool) : Prop :=
  ∃ r s, ray y r s ≠ 0 ∧ chord y r s = A ∧
    rowBill y r s = (j,0) ∧ (br (ray y r s) (point y r) ones = 0 ↔ m = true)

open C22Digits.Center (sign_ne)
variable (h : F) {a : F} (ha : a ≠ 0) {y : Labels} {A T : Keys} {j : ℕ} {m : Bool}

include ha in
theorem normal_change (y : Labels) (r : F) :
    normalSet (changeThree h a y) (changeKey h a r) = changeKeys h a (normalSet y r) := by
  ext z
  obtain ⟨x,rfl⟩ : ∃ x, changeKey h a x = z := (changeEquiv h ha).surjective z
  rw [change_mem h ha,normal_mem,normal_mem,
    (move_point h a y x).form (move_normal h a y r),mul_eq_zero,
    or_iff_right (mul_ne_zero (sign_ne ha) (sign_ne ha))]

include ha in
theorem chord_change (y : Labels) (r s : F) :
    chord (changeThree h a y) (changeKey h a r) (changeKey h a s) =
      changeKeys h a (chord y r s) := by
  ext z
  obtain ⟨x,rfl⟩ : ∃ x, changeKey h a x = z := (changeEquiv h ha).surjective z
  rw [change_mem h ha,chord_mem,chord_mem]
  have he := ((move_ray h a y r s).prod (move_ray h a y r x)).ne
    (mul_ne_zero (sign_ne ha) (sign_ne ha))
  exact ⟨fun e => Classical.byContradiction (fun hn => he.mpr hn e),
    fun e => Classical.byContradiction (fun hn => he.mp hn e)⟩

include ha in
theorem CProof.shift (p : CProof y A j) :
    CProof (changeThree h a y) (changeKeys h a A) j := by
  obtain ⟨r,hn,hr,hb⟩ := p
  have he := (move_normal h a y r).ne (sign_ne ha)
  refine ⟨changeKey h a r,he.mpr hn,
    (normal_change h ha y r).trans (congrArg (changeKeys h a) hr),?_⟩
  unfold columnBill at hb ⊢
  rw [normal_change h ha,changeKeys,Finset.card_image_of_injective _ (change_inj h ha),
    (move_normal h a y r).coords (sign_ne ha)]
  exact hb

include ha in
theorem RProof.shift (p : RProof y A j m) :
    RProof (changeThree h a y) (changeKeys h a A) j m := by
  obtain ⟨r,s,hn,hr,hb,hc⟩ := p
  have he := (move_ray h a y r s).ne (sign_ne ha)
  refine ⟨changeKey h a r,changeKey h a s,he.mpr hn,
    (chord_change h ha y r s).trans (congrArg (changeKeys h a) hr),?_,?_⟩
  · unfold rowBill at hb ⊢
    rw [chord_change h ha,changeKeys,Finset.card_image_of_injective _ (change_inj h ha),
      (move_ray h a y r s).axes (sign_ne ha)]
    exact hb
  · rw [move_cross,mul_eq_zero,or_iff_right (mul_ne_zero (sign_ne ha) (sign_ne ha))]
    exact hc

theorem CProof.group (p : CProof y A j) (hT : T ⊆ A) : Coupled y T := by
  obtain ⟨r,hn,rfl,_⟩ := p
  exact normal_group hn hT

theorem RProof.group (p : RProof y A j m) (hy : Clean y) (ht : T.card = 3)
    (hT : T ⊆ A) : RowLine y T ∧ (Coupled y T ↔ m = true) := by
  obtain ⟨r,s,hn,rfl,_,he⟩ := p
  exact ⟨on_chord hy ht hn hT,(chord_coupled hy ht hn hT).trans he⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
