module

import Cyc22SixSingleCircle
public import Cyc22SevenPhysical

/-!
# Two omitted values cannot hide a nonzero seven-term majority

No prescribed colour, Pascal equation or prime-support bound is needed here.
The two values at ±1 are recovered from two distinct omitted frequencies.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open CentralFold
attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_injective

private theorem spikes (q : C22ProjectiveRoot) (u v : F) (hne : u ≠ v) (a b : ℂ)
    (hu : a * capWave q u + b * capWave q (-u) = 0)
    (hv : a * capWave q v + b * capWave q (-v) = 0) : a = 0 ∧ b = 0 := by
  have at_site (s : F) (hs : a * capWave q s + b * capWave q (-s) = 0) :
      a * capWave q (2*s) + b = 0 := by
    calc
      _ = a * (capWave q s * capWave q s) + b * (capWave q (-s) * capWave q s) := by
        rw [← capWave_add, ← capWave_add, neg_add_cancel, capWave_zero, mul_one, two_mul]
      _ = (a * capWave q s + b * capWave q (-s)) * capWave q s := by ring
      _ = 0 := by rw [hs, zero_mul]
  have hs : capWave q (2*u) ≠ capWave q (2*v) := by
    intro h
    exact hne (mul_left_cancel₀ (show (2 : F) ≠ 0 by decide) (wave_injective q h))
  have hz : a * (capWave q (2*u) - capWave q (2*v)) = 0 := by
    calc
      _ = (a * capWave q (2*u) + b) - (a * capWave q (2*v) + b) := by ring
      _ = 0 := by rw [at_site u hu, at_site v hv, sub_zero]
  have ha : a = 0 := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hs)
  exact ⟨ha, by simpa only [ha, zero_mul, zero_add] using at_site u hu⟩

theorem two_values (q : C22ProjectiveRoot) (f : F → ℂ)
    (h : ∀ r : F, r ≠ 1 → r ≠ -1 → f r = 0) (u : F) :
    (∑ r : F, f r * capWave q (r*u)) =
      f 1 * capWave q u + f (-1) * capWave q (-u) := by
  calc
    _ = ∑ r ∈ ({1, -1} : Finset F), f r * capWave q (r*u) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have h₁ : r ≠ 1 := by intro e; exact hr (by simp [e])
      have h₂ : r ≠ -1 := by intro e; exact hr (by simp [e])
      rw [h r h₁ h₂, zero_mul]
    _ = _ := by
      rw [Finset.sum_insert (show (1 : F) ∉ ({-1} : Finset F) by decide),
        Finset.sum_singleton, one_mul, neg_one_mul]

/-- Exact positive transform at d(y−t). The shift z is retained on a surviving row. -/
theorem recover (q : C22ProjectiveRoot) (M : Finset F) (y z d : F)
    (hd : d ≠ 0) (A : F → ℂ) (t : F) :
    (∑ r : F, majorityWave q M y z d A r * capWave q (r*(d*(y-t)))) =
      if t ∈ M then 11 * (A t * capWave q ((t-y)*z)) else 0 := by
  have term (x : F) :
      (∑ r : F, A x * capWave q ((x-y)*(z+d*r)) * capWave q (r*(d*(y-t)))) =
        if x = t then 11 * (A t * capWave q ((t-y)*z)) else 0 := by
    calc
      _ = ∑ r : F, (A x * capWave q ((x-y)*z)) * capWave q (r*(d*(x-t))) := by
        apply Finset.sum_congr rfl
        intro r _
        have he : (x-y)*(z+d*r) + r*(d*(y-t)) = (x-y)*z + r*(d*(x-t)) := by ring
        rw [mul_assoc, ← capWave_add, he, capWave_add, ← mul_assoc]
      _ = _ := by
        rw [← Finset.mul_sum]
        by_cases hx : x = t
        · subst x
          simp [capWave_zero, show Fintype.card F = 11 from ZMod.card 11, mul_comm]
        · rw [capWave_sum q (mul_ne_zero hd (sub_ne_zero.mpr hx)), mul_zero, ite_eq_right hx]
  simp only [majorityWave, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [term]
  by_cases ht : t ∈ M
  · rw [ite_eq_left ht, Finset.sum_eq_single t]
    · rw [ite_eq_left rfl]
    · intro x _ hx
      rw [ite_eq_right hx]
    · intro h
      exact (h ht).elim
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro x hx
    have he : x ≠ t := by intro h; exact ht (h ▸ hx)
    rw [ite_eq_right he]

/-- Nine actual zero values force all seven coefficients to vanish. -/
theorem majority_unique (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (y z d : F) (hd : d ≠ 0) (A : F → ℂ)
    (h : ∀ r : F, r ≠ 1 → r ≠ -1 → majorityWave q M y z d A r = 0) :
    ∀ x ∈ M, A x = 0 := by
  let f := majorityWave q M y z d A
  have omitted (t : F) (ht : t ∉ M) :
      f 1 * capWave q (d*(y-t)) + f (-1) * capWave q (-(d*(y-t))) = 0 := by
    have hv := recover q M y z d hd A t
    rw [two_values q (majorityWave q M y z d A) h, ite_eq_right ht] at hv
    exact hv
  obtain ⟨i, hi, j, hj, k, _, hk⟩ := omitted_quartic M hM y d hd
  have hij : d*(y-i) ≠ d*(y-j) := by
    intro e
    apply hk
    rw [e]
    simp [quarticMinor]
  obtain ⟨h₁, h₂⟩ := spikes q _ _ hij (f 1) (f (-1)) (omitted i hi) (omitted j hj)
  intro x hx
  have he := recover q M y z d hd A x
  change (∑ r : F, f r * capWave q (r*(d*(y-x)))) = _ at he
  rw [two_values q f h, h₁, h₂, zero_mul, zero_mul, zero_add, ite_eq_left hx] at he
  have hz : A x * capWave q ((x-y)*z) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  exact (mul_eq_zero.mp hz).resolve_right (capWave_ne q _)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
