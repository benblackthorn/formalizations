module

public import Cyc22SixSinglePeriod

/-! The two fifth-power periods add to minus one, at the original root. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {D : Finset F} {l t u : F}

private theorem expanded (hd : PowerMask D l) (t : F) :
    price q D l t = ∑ w : F, if w^5 = l^5 then capWave q (w*t) else 0 := by
  have h : Finset.univ.filter (fun w : F => w^5 = l^5) = insert l D := by
    ext w
    rw [Finset.mem_filter, completed hd]
    simp
  rw [price_sum q hd, ← Finset.sum_filter, h]

private theorem split_root (hl : l ≠ 0) (w : F) (a : ℂ) :
    (if w^5 = l^5 then a else 0) + (if w^5 = -(l^5) then a else 0) =
      a - (if w = 0 then a else 0) := by
  have hn := pow_ne_zero 5 hl
  by_cases hw : w = 0
  · subst w
    simp [hn.symm, (neg_ne_zero.mpr hn).symm]
  have h₂ : l^5 ≠ -(l^5) := by
    intro he
    have h : (2 : F)*l^5 = 0 := by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self]
    exact (mul_ne_zero (by decide : (2 : F) ≠ 0) hn) h
  by_cases hh : w^5 = l^5
  · simp [hh, hw, h₂]
  simp [hw, opposite_fifth hw hl hh, h₂.symm]

theorem price_pair (hd : PowerMask D l) (hl : l ≠ 0) (ht : t ≠ 0) :
    price q D l t + price q D l (-t) = -1 := by
  have he : price q D l (-t) =
      ∑ w : F, if w^5 = -(l^5) then capWave q (w*t) else 0 := by
    rw [expanded q hd]
    refine Fintype.sum_equiv (Equiv.neg F) _ _ ?_
    intro w
    change (if w^5 = l^5 then capWave q (w*(-t)) else 0) =
      (if (-w)^5 = -(l^5) then capWave q ((-w)*t) else 0)
    simp only [show (-w)^5 = -(w^5) by ring, neg_inj, mul_neg, neg_mul]
  rw [he, expanded q hd, ← Finset.sum_add_distrib]
  simp only [split_root hl, Finset.sum_sub_distrib, capWave_sum q ht]
  simp [capWave_zero]

theorem price_other (hd : PowerMask D l) (hl : l ≠ 0)
    (ht : t ≠ 0) (hu : u ≠ 0) (h : t^5 ≠ u^5) :
    price q D l t = -1 - price q D l u := by
  have hr : t^5 = (-u)^5 := (opposite_fifth ht hu h).trans (by ring)
  rw [price_held q hd ht (neg_ne_zero.mpr hu) hr, eq_sub_iff_add_eq, add_comm]
  exact price_pair q hd hl hu

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
