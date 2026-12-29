module

public import Cyc22DigitsLabelCentralFlatJetDuoOrdinaryCard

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Union of the two marks and the two gap sites. -/
abbrev allMarks (X : DuoPlate) : Keys := {X.u,X.v,X.h,X.k}
/-- Sum of the squared upper marks. -/
abbrev topTwo (X : DuoPlate) : F := X.u^2+X.v^2
/-- Sum of the squared gap sites. -/
abbrev gapTwo (X : DuoPlate) : F := X.h^2+X.k^2
/-- Mean zero for the first triple and one for the second. -/
abbrev UnitMeans (X : DuoPlate) := mean X.y = 0 ∧ mean X.t = 1

/-- Clean silent configuration in the prescribed mean normalization. -/
structure Anchor (X : DuoPlate) : Prop where
  clean : X.Cleanly
  quiet : X.Silent
  unit : X.UnitMeans
  labels : X.N = shiftNeg
  marks : X.allMarks = shiftMarked

variable {a d : F}

/-- Inverse translation and dilation on both coordinate pairs. -/
abbrev back (X : DuoPlate) (s a r d : F) :=
  X.travel (-(a⁻¹*s)) a⁻¹ (-(d⁻¹*r)) d⁻¹

theorem return_travel (X : DuoPlate) (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    (X.back s a r d).travel s a r d = X := by
  rw [back,twice,mul_neg,mul_neg,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ ha,mul_inv_cancel₀ hd,one_mul,one_mul,add_neg_cancel,add_neg_cancel,
    travel_of_id]

theorem marks_travel (X : DuoPlate) (s a r d : F) :
    (X.travel s a r d).allMarks = changeKeys r d X.allMarks :=
  (four_image _ _ _ _ _ _).symm

theorem unit_back (X : DuoPlate) (ha : a ≠ 0) (he : a = mean X.t-mean X.y) (r d : F) :
    (X.back (mean X.y) a r d).UnitMeans := by
  change mean (changeThree _ _ X.y) = 0 ∧ mean (changeThree _ _ X.t) = 1
  rw [change_mean,change_mean,neg_add_cancel]
  refine ⟨rfl,?_⟩
  calc
    _ = a⁻¹*(mean X.t-mean X.y) := by ring
    _ = _ := by rw [← he,inv_mul_cancel₀ ha]

theorem anchors (hx : X.Cleanly) (he : X.Silent) (hc : X.N.card = 3)
    (hm : mean X.t ≠ mean X.y) : ∃ Z, Z.Anchor ∧ Covered X Z := by
  have ha := sub_ne_zero.mpr hm
  obtain ⟨h₀,h₁⟩ := lead_moment hx.2.2 (duo_tests hx.1 hx.2.1 he)
  obtain ⟨r,d,hd,hn,hp⟩ := hx.2.2.delay_shape hc h₀ ((mul_eq_zero.mp h₁).resolve_left ha)
  let s := mean X.y
  let a := mean X.t-mean X.y
  let Z := X.back s a r d
  have hz : Z.travel s a r d = X := return_travel X s ha r hd
  have hN : changeKeys r d Z.N = X.N := congrArg DuoPlate.N hz
  have hP : changeKeys r d Z.allMarks = X.allMarks :=
    (marks_travel _ _ _ _ _).symm.trans (congrArg allMarks hz)
  refine ⟨Z,⟨?_,?_,unit_back X ha rfl r d,?_,?_⟩,s,a,r,d,ha,hd,?_⟩
  · exact hx.travel _ (inv_ne_zero ha) _ (inv_ne_zero hd)
  · apply (travel_silent _ s ha r hd).mp
    rw [hz]
    exact he
  · exact Finset.image_injective (change_inj r hd) (hN.trans hn)
  · exact Finset.image_injective (change_inj r hd) (hP.trans hp)
  rw [hz]
  exact into_same X

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
