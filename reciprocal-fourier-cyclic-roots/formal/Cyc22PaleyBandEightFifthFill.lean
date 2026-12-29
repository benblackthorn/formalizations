module

public import Cyc22PaleyBandEightFifthRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable {S : Keys} {e v : F}

theorem scale_sum (q : C22ProjectiveRoot) (he : Polarity e) {k : F} (hk : k ≠ 0) :
    (∑ t ∈ layer5 e, capWave q (t*k)) =
      ∑ x ∈ layer5 (e*k^5), capWave q x := by
  have hi : Function.Injective (fun x : F => x*k) :=
    fun _ _ h => mul_right_cancel₀ hk h
  rw [← scale5 he hk,Finset.sum_image hi.injOn]

/-- Complete the one opposite level at the two free holes. The coefficient
on the distinguished central hole is minus its same-q sum, and does not
have to be nonzero; the minus layer has actual coefficient 1. -/
theorem Selection.complete (s : Selection e S) (q : C22ProjectiveRoot) (hv : v ≠ 0) :
    Circuit q (removeFifth v) (vacant e S) S := by
  let a := ∑ x ∈ layer5 (-e*v^5), capWave q x
  let w : Signal := fun x => if x = 0 then -a else 1
  refine ⟨w,1,one_ne_zero,?_⟩
  intro k hk
  have hn : k ≠ 0 := fun h => gap_live hv (h ▸ hk)
  have hr : Disjoint (remnant e S) S :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hm : (∑ t ∈ remnant e S, w t * capWave q (t*k)) =
      ∑ t ∈ remnant e S, capWave q (t*k) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≠ 0 := fun h => s.missing (h ▸ ht)
    rw [show w t = 1 from ite_eq_right ht',one_mul]
  rw [vacant,Finset.sum_insert s.missing,hm,zero_mul,capWave_zero,
    show w 0 = -a from ite_eq_left rfl,mul_one,one_mul,add_assoc,
    ← Finset.sum_union hr,s.cover,scale_sum q (flip_sign s.sign) hn,
    (gap_mem.mp hk).1]
  exact neg_add_cancel _

theorem Selection.supply (s : Selection e S) (q : C22ProjectiveRoot) (hv : v ≠ 0)
    (z : F) : Sides (removeFifth v) (move z (vacant e S)) (move z S) ∧
      Circuit q (removeFifth v) (move z (vacant e S)) (move z S) := by
  refine ⟨⟨gap_card hv,gap_live hv,?_,?_,move_apart s.disjoint⟩,
    (translate_iff q z).mpr (s.complete q hv)⟩
  · rw [move_card,s.holes]
  · rw [move_card,s.size]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
