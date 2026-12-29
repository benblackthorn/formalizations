module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightTieReflection
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {K N H : Keys} {u : F}

/-- Interpolate on K minus t; opposite keys remaining there force
the equation at t from the equation at −t. The true coefficient
on the whole negative layer is one, hence not zero. -/
theorem even_return (q : C22ProjectiveRoot) (hu : u ≠ 0) (hk : EvenKeys K)
    (hn : EvenKeys N) (hc : K.card = 4) (hz : 0 ∉ K) :
    Circuit q K (holes u (-u)) N := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < K.card by rw [hc]; decide)
  obtain ⟨a,ha,hb,hab⟩ := inside_pair hk hc hz ht
  have d := opposite_self hu
  have hcard : (holes u (-u)).card = (K.erase t).card := by
    rw [d.hole_size,Finset.card_erase_of_mem ht,hc]
  let target : Signal := fun k => -(∑ x ∈ N, capWave q (x*k))
  have hm (k : F) : target (-k) = target k := by
    dsimp only [target]
    rw [EvenKeys.wave hn]
  obtain ⟨w,hw,hg⟩ := interpolate q hcard target
  let f : Signal := fun k =>
    w 0 + w u*capWave q (k*u) + w (-u)*capWave q (k*(-u))
  have he (k : F) (h : k ∈ K.erase t) : f k = target k := by
    have hh := hg k h
    rw [within_ft q hw] at hh
    rw [show f k = _ from (hole_value d q w k).symm]
    simpa only [mul_comm k] using hh
  have hpair : f a = f (-a) := by rw [he _ ha,he _ hb,hm]
  have hsum : t+ -t = a+ -a := by ring
  have hf : f t = f (-t) := reflected_transfer q hu hab hsum w hpair
  have hm' : -t ∈ K.erase t :=
    Finset.mem_erase.mpr ⟨(apart_neg (fun e => hz (e ▸ ht))).symm,hk t ht⟩
  have hall (k : F) (h : k ∈ K) : f k = target k := by
    by_cases e : k = t
    · rw [e,hf,he _ hm',hm]
    · exact he k (Finset.mem_erase.mpr ⟨e,h⟩)
  refine ⟨w,1,one_ne_zero,?_⟩
  intro k h
  rw [hole_value d,one_mul]
  exact add_eq_zero_iff_eq_neg.mpr (hall k h)

theorem moved_tableau (d : Tableau K H N) (z : F) :
    Tableau K (move z H) (move z N) :=
  ⟨d.four,d.nz,by rw [move_card,d.three],by rw [move_card,d.minus],move_apart d.apart⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
