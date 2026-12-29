module

public import RFT31IncidenceOrder
public import RFT31GraphRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

theorem same_sum (x v : ZMod n → ℂ) (h : ZMod n) :
    weighted Finset.univ (coeff n 0) (phase x v h 0) = lag x h - lag v h := by
  simp [weighted, coeff, phase, Fintype.sum_sum_type, lag, sub_eq_add_neg]

theorem mate_sum (x v : ZMod n → ℂ) (h : ZMod n) :
    weighted Finset.univ (coeff n 1) (phase x v h 1) = lag x h + (lag v h + 2) := by
  simp [weighted, coeff, phase, Fintype.sum_sum_type, lag]

theorem same_relation (hω : IsPrimitiveRoot ω n) (he : profile ω x = profile ω v) :
    relation x v 0 := by
  have h : lag x = lag v := transform_injective hω he
  intro j _
  rw [same_sum, h, sub_self]

theorem mate_relation (hm : mating v x) : relation x v 1 := by
  intro h hh
  rw [mate_sum, ← add_assoc, add_comm (lag x h), hm h hh, neg_add_cancel]

theorem lag_zero (hx : torsion x) : lag x 0 = (n : ℂ) := by
  simp [lag, fun j => div_self (torsion_ne (hx j)), ZMod.card]

theorem combined_lag (hx : torsion x) (hv : torsion v) (hm : mating v x) (j : ZMod n) :
    lag x j + lag v j = (if j = 0 then 2 * ((n : ℂ) + 1) else 0) - 2 := by
  by_cases he : j = 0
  · subst j
    rw [lag_zero hx, lag_zero hv, ite_eq_left rfl]
    ring
  · rw [ite_eq_right he, add_comm, hm j he, zero_sub]

theorem opposite_profile (hω : IsPrimitiveRoot ω n) (hx : torsion x) (hv : torsion v)
    (hm : mating v x) : profile ω x = opposite ω v := by
  funext k
  apply eq_sub_iff_add_eq.mpr
  have hw : (∑ j, character ω k j) = if k = 0 then (n : ℂ) else 0 := by
    calc
      _ = ∑ j, character ω j k := Finset.sum_congr rfl (fun j _ => character_flip ω k j)
      _ = _ := character_total hω k
  calc
    _ = ∑ j, character ω k j * (lag x j + lag v j) := by
      simp only [profile, transform, mul_add, Finset.sum_add_distrib]
    _ = 2 * ((n : ℂ) + 1) - (if k = 0 then (n : ℂ) else 0) * 2 := by
      simp only [combined_lag hx hv hm, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw]
      simp [mul_ite, character]
    _ = _ := by unfold pooled; split <;> ring

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
