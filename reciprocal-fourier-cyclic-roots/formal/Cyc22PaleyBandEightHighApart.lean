module

public import Cyc22PaleyBandEightHighRays

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

theorem triple_insert (h : F) : triple h = insert 0 (dyad h) := rfl

theorem triple_inj {i j : Fin 5} (h : triple (fourRay i) = triple (fourRay j)) : i = j := by
  have hi (k : Fin 5) : (triple (fourRay k)).erase 0 = dyad (fourRay k) := by
    have hn := four_ray_ne k
    rw [triple_insert,Finset.erase_insert (by simp [dyad,hn.symm,(neg_ne_zero.mpr hn).symm])]
  apply dyad_inj
  rw [← hi,← hi,h]

theorem sign_eq {a d : F} (h : a ∈ dyad d) : dyad a = dyad d := by
  simp only [dyad,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h
  · rw [h]
  · rw [h,dyad_neg]

theorem distinct_iff {h d : F} (hd : d ≠ 0) :
    Disjoint (triple h) (dyad d) ↔ dyad d ≠ dyad h := by
  constructor
  · intro hs he
    have hm : d ∈ dyad d := by simp [dyad]
    have hp : d ∈ triple h := by rw [triple_insert,← he]; exact Finset.mem_insert_of_mem hm
    exact Finset.disjoint_left.mp hs hp hm
  · intro hn
    refine Finset.disjoint_left.mpr fun x hx he => ?_
    rw [triple_insert,Finset.mem_insert] at hx
    rcases hx with rfl|hx
    · simp [dyad,hd.symm,(neg_ne_zero.mpr hd).symm] at he
    · exact hn ((sign_eq he).symm.trans (sign_eq hx))

theorem double_free {h : F} (hh : h ≠ 0) :
    Disjoint (triple h) (dyad (2*h)) := by
  rw [distinct_iff (mul_ne_zero (by decide) hh)]
  intro he
  have ht : 2*h ∈ dyad h := by rw [← he]; simp [dyad]
  simp only [dyad,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with he|he
  · apply hh
    linear_combination he
  · apply mul_ne_zero (show (3:F) ≠ 0 by decide) hh
    linear_combination he

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
