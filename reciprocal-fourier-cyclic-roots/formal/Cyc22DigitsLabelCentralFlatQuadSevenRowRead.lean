module

public import Cyc22DigitsLabelCentralFlatQuadSevenCurve

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

theorem card_unit (h : Y.card = 4) : HasSize Y := by
  rw [HasSize,h]; decide

theorem Triple.agree {A B : Triple} (hq : A.q = B.q) (hu : A.u = B.u) (he : A.e = B.e) :
    A = B := by
  cases A
  cases B
  dsimp at hq hu he
  subst_vars
  rfl

theorem moved_data (h : Y.card = 4) (x : F) (ha : a ≠ 0) :
    dataAt (changeKeys x a Y) = scaled a (dataAt Y) := by
  have hh : average (changeKeys x a Y) = x + a * average Y :=
    move_mid x ha (card_unit h)
  have he : (∏ z ∈ changeKeys x a Y, (z - average (changeKeys x a Y))) =
      a^4 * ∏ z ∈ Y, (z - average Y) := by
    rw [hh,changeKeys,Finset.prod_image (change_inj x ha).injOn]
    simp only [changeKey,add_sub_add_left_eq_sub,← mul_sub,Finset.prod_mul_distrib,
      Finset.prod_const,h]
  exact Triple.agree (move_turn x ha (card_unit h) 2)
    (move_turn x ha (card_unit h) 3) he

theorem row_read (hy : Y.card = 4) :
    Legal (dataAt Y) ∧ changeKeys (average Y) 1 (curve (dataAt Y)) = Y := by
  obtain ⟨i,r,d,hd,hh⟩ := cloud_exists hy
  rw [shift_sites] at hh
  have hu := slope_unit hd
  have h4 := four_sites (cloud_clean i)
  obtain ⟨h0,h1,h2⟩ := anchor i
  rw [← hh,moved_data h4 r hu]
  refine ⟨scaled_legal h1 hu,?_⟩
  have hm : average (changeKeys r d (positions (cloud i))) = r := by
    change mid (changeKeys r d (positions (cloud i))) = r
    change mid (positions (cloud i)) = 0 at h0
    rw [move_mid r hu (card_unit h4),h0,mul_zero,add_zero]
  rw [hm,scaled_curve _ hu,h2,compose_keys,mul_zero,add_zero,one_mul]

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
