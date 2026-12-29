module

public import Cyc22DigitsLabelCentralFlatJetDuoColumnMeans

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

theorem ordinary_signature (e : Bool) :
    (ordinary e).ZeroWord ∧ (ordinary e).topSum+(ordinary e).gapSum = 3 := by
  cases e <;> decide

theorem ordinary_detect (i j : Bool) :
    (ordinary i).topSum = (ordinary j).topSum → i = j := by
  cases i <;> cases j <;> decide

theorem ordinary_unique : DistinctWords ordinary false := by
  intro w z s a r d S A R D ha hd hA hD hs
  have hm := tilt_ne hd
  have hM := tilt_ne hD
  obtain ⟨hr,ht,hg⟩ := column_means (ordinary_clean w) (ordinary_clean z)
    (ordinary_signature w).1 (ordinary_signature z).1 ha hm hA hM hs
  have he : d = D := by
    apply mul_right_cancel₀ (by decide : (3 : F) ≠ 0)
    calc
      _ = d*(ordinary w).topSum+d*(ordinary w).gapSum := by
        rw [← mul_add,(ordinary_signature w).2]
      _ = _ := by rw [ht,hg,← mul_add,(ordinary_signature z).2]
  subst D
  have hw := ordinary_detect w z (mul_left_cancel₀ hm ht)
  subst z
  obtain ⟨hh,hv⟩ := row_parameters (ordinary_clean w) (ordinary_data w).2.2.1 ha hA hs
  exact ⟨rfl,hh,hv,hr,rfl⟩

theorem ordinary_iff (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ regularPairs q ↔ placements ordinary false p := by
  rw [mem_regular]
  constructor
  · rintro ⟨hm,hh⟩
    obtain ⟨X,b,c,hx,he,hc,rfl⟩ := four_in hm
    have hu : ∃ l : Bool, Covered X (ordinary l) := by
      rcases regular_all q hx he hc ((common_face hx b c).mp hh) with h|h
      · exact ⟨false,h⟩
      exact ⟨true,h.mirror⟩
    obtain ⟨l,s,a,r,d,ha,hd,hs⟩ := hu
    exact ⟨l,b,c,s,a,r,d,ha,free_tilt.mpr hd,(hs.place b c).symm⟩
  rintro ⟨l,b,c,s,a,r,d,ha,hd,rfl⟩
  have hn := tilt_ne hd
  have hx := ordinary_clean l
  obtain ⟨_,hc,_,hm⟩ := ordinary_data l
  exact ⟨placed_member q hx (ordinary_silent q l) hc b c s ha r hn,
    (common_face (hx.travel s ha r hn) b c).mpr ((travel_mean _ s ha r d).mpr hm)⟩

theorem ordinary_count (q : C22ProjectiveRoot) : (regularPairs q).card = 96800 := by
  rw [draw_card ordinary false _ ordinary_clean ordinary_unique (ordinary_iff q)]
  decide

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
