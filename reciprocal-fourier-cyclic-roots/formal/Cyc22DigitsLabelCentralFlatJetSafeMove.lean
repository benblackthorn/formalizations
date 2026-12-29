module

public import Cyc22DigitsLabelCentralFlatJetHoleBill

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

open C22Digits.Center (sign_ne)

variable {y : Labels} {h a r s : F} {A : Keys} {j : ℕ}

theorem RowSafe.shift (h : F) (ha : a ≠ 0) (hs : RowSafe y r s) :
    RowSafe (changeThree h a y) (changeKey h a r) (changeKey h a s) := by
  rcases hs with hm | ⟨i,hi⟩
  · left
    intro i he
    apply hm i
    apply mul_left_cancel₀ ha
    calc
      _ = 3*changeThree h a y i - 3*h := by unfold changeThree changeKey; ring
      _ = _ := by rw [he,change_total]; ring
  right
  refine ⟨i,?_⟩
  by_contra hh
  have hk := ((move_ray h a y r s).prod (stationary (basisSlot i))).ne
    (mul_ne_zero (sign_ne ha) one_ne_zero)
  exact hk.mp hh hi

theorem SafePlaque.shift (h : F) (ha : a ≠ 0) (hp : SafePlaque y A j) :
    SafePlaque (changeThree h a y) (changeKeys h a A) j := by
  obtain ⟨r,s,hn,hk,hj,hs⟩ := hp
  have hm := move_ray h a y r s
  refine ⟨changeKey h a r,changeKey h a s,(hm.ne (sign_ne ha)).mpr hn,
    (chord_change h ha y r s).trans (congrArg (changeKeys h a) hk),?_,hs.shift h ha⟩
  unfold rowBill at hj ⊢
  rw [chord_change h ha,changeKeys,Finset.card_image_of_injective _ (change_inj h ha),
    hm.axes (sign_ne ha)]
  exact hj

theorem safe_frame (e : Bool) (i : Fin (nR e)) :
    SafePlaque (frame e) (rData e i).keys (rData e i).loss := by
  obtain ⟨hn,he,hl,_,_⟩ := r_checks e i
  have hh := sketch_honest e
  let p := rData e i
  refine ⟨p.anchor,p.peer,?_,(hh.chord _ _).trans he,?_,?_⟩
  · rw [← hh.line p.anchor p.peer]
    exact mt (embed_flat _).mp hn
  · rw [rowBill,hh.chord,he,← hh.line p.anchor p.peer,embed_axes,hl]
  · cases e
    · exact Or.inl skew_no_mid
    exact Or.inr (sym_axis i)

theorem safe_move {e : Bool} {p : F × F} (hp : p ∈ routings e) (i : Fin (nR e)) :
    SafePlaque (routed e p) (rBlock e p i) (rData e i).loss :=
  SafePlaque.shift p.1 (tilt_ne (routing hp)) (safe_frame e i)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
