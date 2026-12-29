module

public import Cyc22ReversePaleyPeriods

/-! Completion at the missing label keeps the exact diagonal before any sign test. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  (tone_zero)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_plus → tone_pos

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_minus → tone_neg

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Half the difference of the two colour sums. -/
noncomputable abbrev bias (q : C22ProjectiveRoot) (k : F) : ℂ :=
  (amount q k N - amount q k P)/2

theorem bias_ne (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) : bias q k ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (amount_ne q hk).symm) (by norm_num)

theorem period_zero (q : C22ProjectiveRoot) (k : F) : period q k 0 = 5 := by
  simp [period,phase_zero,counts.1]

theorem diagonal (q : C22ProjectiveRoot) (k : F) :
    period q k 0 - 11/2 = -1/2 := by rw [period_zero]; norm_num

theorem signed_value (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) (e t : F) :
    period q k (t-e) - 11/2 * (if e=t then 1 else 0) =
      bias q k * (word e t : ℂ) - 1/2 := by
  by_cases he : e = t
  · subst t
    rw [sub_self,ite_eq_left rfl,mul_one,diagonal,word,sub_self,tone_zero,Int.cast_zero]
    ring
  have hx : t-e ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  rw [ite_eq_right he,mul_zero,sub_zero]
  have hw : word e t = -tone (t-e) := by rw [word_dir,neg_neg]
  rw [hw,bias]
  have ha := amount_sum q hk
  rcases (classes (t-e)).resolve_left hx with hp | hn
  · have j : period q k (t-e) = amount q k P := by
      apply period_amount q hx counts.1
      intro x h
      rw [in_P,mul_pow,hp,(in_P x).mp h,one_mul]
    rw [j,tone_pos hp,Int.cast_neg,Int.cast_one]
    linear_combination (1/2) * ha
  have j : period q k (t-e) = amount q k N := by
    apply period_amount q hx counts.2
    intro x h
    rw [in_N,mul_pow,hn,(in_P x).mp h,mul_one]
  rw [j,tone_neg hn,neg_neg,Int.cast_one]
  linear_combination (1/2) * ha

theorem full_entry (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) (e t : F) :
    phase q k t * restCol q k short t e =
      phase q k e * (bias q k * (word e t : ℂ) - 1/2) -
      phase q k (2*t)*phase q k (-e) := by
  rw [← signed_value q hk]
  have h := congrArg (fun z : ℂ => phase q k t * z) (completed q k (t-e))
  change phase q k t * (_ + _) = phase q k t * (_ * _) at h
  rw [mul_add,← mul_assoc,phase_mul q k t (-(t-e)),show t + -(t-e) = e by ring] at h
  have hj : phase q k t * phase q k (t-e) = phase q k (2*t)*phase q k (-e) := by
    rw [phase_mul,phase_mul,show t+(t-e) = 2*t + -e by ring]
  have hd : phase q k t * (if e=t then (1 : ℂ) else 0) =
      phase q k e * (if e=t then (1 : ℂ) else 0) := by
    by_cases hx : e=t <;> simp [hx]
  rw [hj] at h
  unfold restCol
  linear_combination h - (11/2)*hd

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
