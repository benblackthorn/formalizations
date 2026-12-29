module

public import Cyc22SixSinglePair

/-! A diagonal character from the completed offsets rules out equal periods. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {D : Finset F} {l t u : F}

theorem full_diagonal (q : C22ProjectiveRoot) :
    (∑ t : F, capWave q (t*0)) = 11 := by
  have hcard : Fintype.card F = 11 := ZMod.card 11
  simp [capWave_zero, hcard]

private theorem read_offset (hd : PowerMask D l) :
    (∑ t : F, price q D l t * capWave q (t*(-l))) = 11 := by
  simp only [price_sum q hd, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (w t : F) : capWave q (w*t) * capWave q (t*(-l)) =
      capWave q (t*(w-l)) := by
    rw [← capWave_add]
    congr 1
    ring
  simp_rw [he]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_insert_self _ _)]
  · rw [sub_self, full_diagonal]
  intro w _ hw
  exact capWave_sum q (sub_ne_zero.mpr hw)

theorem price_gap (hd : PowerMask D l) (hl : l ≠ 0) (hc : D.card = 4) (hu : u ≠ 0) :
    2 * price q D l u + 1 ≠ 0 := by
  intro he
  have hflat (t : F) (ht : t ≠ 0) : 2 * price q D l t + 1 = 0 := by
    by_cases hh : t^5 = u^5
    · rwa [price_held q hd ht hu hh]
    rw [price_other q hd hl ht hu hh]
    calc
      _ = -(2 * price q D l u + 1) := by ring
      _ = 0 := by rw [he, neg_zero]
  have hg : (∑ t : F, (2 * price q D l t + 1) * capWave q (t*(-l))) = 11 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · have hnot : l ∉ D := fun h => ((hd l).mp h).2 rfl
      simp only [price_sum q hd, mul_zero, zero_mul, capWave_zero, Finset.sum_const,
        Finset.card_insert_of_notMem hnot, hc]
      norm_num
    intro t _ ht
    rw [hflat t ht, zero_mul]
  simp only [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    read_offset q hd, capWave_sum q (neg_ne_zero.mpr hl)] at hg
  norm_num at hg

theorem price_class (hd : PowerMask D l) (hl : l ≠ 0) (hc : D.card = 4)
    (ht : t ≠ 0) (hu : u ≠ 0) : price q D l t = price q D l u ↔ t^5 = u^5 := by
  refine ⟨fun h => ?_, price_held q hd ht hu⟩
  by_contra hn
  exact price_gap q hd hl hc hu (by
    calc
      _ = price q D l u - (-1 - price q D l u) := by ring
      _ = 0 := by rw [← price_other q hd hl ht hu hn, h, sub_self])

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
