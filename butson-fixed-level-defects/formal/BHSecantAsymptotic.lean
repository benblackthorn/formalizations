module

public import BHSecantAsymptoticStatement

import BHSecantAsymptoticGamma
import BHSecantAsymptoticBound
import BHSecantCounts
import BHTransposition

/-! Divide both counts by the cube of the prime. The discarded phases have
zero limit on this scale, so the same quotient argument applies before and
after dephasing. The transposition also gives a lower bound for the maximum. -/

public section

namespace Butson.Secant

open BHT10Inversion Filter Equiv
open scoped Topology

noncomputable section

private theorem primes_large : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Nat.Primes.coe_nat_injective.tendsto_cofinite

private theorem five_le : ∀ᶠ p : Nat.Primes in cofinite, 5 ≤ p.val :=
  primes_large.eventually (eventually_ge_atTop 5)

private theorem prime_pos (p : Nat.Primes) : (0 : ℝ) < p.val := by
  exact_mod_cast p.property.pos

private def w (p : Nat.Primes) : ℝ := (p.val : ℝ)⁻¹

private theorem w_limit : Tendsto w cofinite (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp primes_large)

private theorem shifted_gamma_limit :
    Tendsto (fun p : Nat.Primes => (gamma (p.val - 1) : ℝ) / (↑(p.val - 1) : ℝ) ^ 2)
      cofinite (𝓝 0) := by
  have h : Tendsto (fun p : Nat.Primes => p.val - 1) cofinite atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [primes_large.eventually (eventually_ge_atTop (b + 1))] with p hp
    change b + 1 ≤ p.val at hp
    omega
  exact gamma_estimate.2.comp h

private theorem dephased_real :
    Tendsto (fun p : Nat.Primes => ((swapDephased p).1 : ℝ) / (p.val : ℝ) ^ 3)
      cofinite (𝓝 1) := by
  have h : Tendsto (fun p => (1 - w p) * (1 - 4 * w p + 11 * w p ^ 2))
      cofinite (𝓝 1) := by
    have one : Tendsto (fun _ : Nat.Primes => (1 : ℝ)) cofinite (𝓝 1) := tendsto_const_nhds
    simpa using (one.sub w_limit).mul
      ((one.sub (w_limit.const_mul 4)).add ((w_limit.pow 2).const_mul 11))
  apply h.congr'
  filter_upwards [five_le] with p hp
  let : Fact p.val.Prime := ⟨p.property⟩
  have e : (swapDephased p).1 = (p.val - 1) * (p.val ^ 2 - 4 * p.val + 11) :=
    (Transposition.totals p.val hp).2.2.1
  have h4 : 4 * p.val ≤ p.val ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have pos := prime_pos p
  rw [e, Nat.cast_mul, Nat.cast_sub p.property.one_lt.le, Nat.cast_add, Nat.cast_sub h4]
  unfold w
  push_cast
  field_simp

private theorem dephased_rational :
    Tendsto (fun p : Nat.Primes => ((swapDephased p).2 : ℝ) / (p.val : ℝ) ^ 3)
      cofinite (𝓝 0) := by
  have h : Tendsto (fun p : Nat.Primes =>
      (gamma (p.val - 1) : ℝ) / (↑(p.val - 1) : ℝ) ^ 2 * (1 - w p) ^ 3 +
      2 * (1 - w p) * w p ^ 2) cofinite (𝓝 0) := by
    have one : Tendsto (fun _ : Nat.Primes => (1 : ℝ)) cofinite (𝓝 1) := tendsto_const_nhds
    have sub := one.sub w_limit
    simpa using (shifted_gamma_limit.mul (sub.pow 3)).add
      ((sub.const_mul 2).mul (w_limit.pow 2))
  apply h.congr'
  filter_upwards [five_le] with p hp
  let : Fact p.val.Prime := ⟨p.property⟩
  have e : (swapDephased p).2 = (p.val - 1) * (gamma (p.val - 1) + 2) :=
    (Transposition.totals p.val hp).2.2.2
  have pos := prime_pos p
  have sub : (p.val : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast p.property.one_lt.ne')
  rw [e, Nat.cast_mul, Nat.cast_sub p.property.one_lt.le]
  unfold w
  push_cast
  field_simp

private theorem phase_limit :
    Tendsto (fun p : Nat.Primes => ((2 * p.val ^ 2 - 1 : ℕ) : ℝ) / (p.val : ℝ) ^ 3)
      cofinite (𝓝 0) := by
  have h : Tendsto (fun p => 2 * w p - w p ^ 3) cofinite (𝓝 0) := by
    simpa using (w_limit.const_mul 2).sub (w_limit.pow 3)
  apply h.congr'
  refine Eventually.of_forall fun p => ?_
  have pos := prime_pos p
  have hp := p.property.pos
  dsimp only
  rw [Nat.cast_sub (show 1 ≤ 2 * p.val ^ 2 from Nat.succ_le_of_lt (by positivity))]
  unfold w
  push_cast
  field_simp

private theorem phase_bounds (p : Nat.Primes) (hp : 5 ≤ p.val) :
    2 * p.val ^ 2 - 1 ≤ (swapCounts p).2 ∧ (swapCounts p).2 ≤ (swapCounts p).1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have ho := p.property.odd_of_ne_two (by omega)
  refine ⟨?_, (comparison p.val ho (swap 0 1)).2.1⟩
  have e : (swapCounts p).2 - (2 * p.val ^ 2 - 1) = (p.val - 1) * (gamma (p.val - 1) + 2) :=
    (Transposition.totals p.val hp).2.2.2
  apply le_of_lt
  rw [← tsub_pos_iff_lt, e]
  exact Nat.mul_pos (by omega) (by omega)

private theorem restore_phases {u : Nat.Primes → ℕ} {x : ℝ}
    (le : ∀ p : Nat.Primes, 5 ≤ p.val → 2 * p.val ^ 2 - 1 ≤ u p)
    (h : Tendsto (fun p : Nat.Primes =>
        ((u p - (2 * p.val ^ 2 - 1) : ℕ) : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 x)) :
    Tendsto (fun p => (u p : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 x) := by
  have hsum := h.add phase_limit
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [five_le] with p hp
  rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel (le p hp)]

private theorem share {u v : Nat.Primes → ℕ}
    (hu : Tendsto (fun p => (u p : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 0))
    (hv : Tendsto (fun p => (v p : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 1)) :
    Tendsto (fun p => (u p : ℝ) / v p) cofinite (𝓝 0) := by
  have h := hu.div hv one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun p =>
    div_div_div_cancel_right₀ (pow_ne_zero 3 (prime_pos p).ne') _ _)

/-- As the prime varies, the two rational shares vanish and the transposition
gap and the largest gap have the same cubic leading term. -/
theorem prime_limits : PrimeLimits := by
  have real := restore_phases (u := fun p => (swapCounts p).1)
    (fun p hp => (phase_bounds p hp).1.trans (phase_bounds p hp).2) dephased_real
  have rational := restore_phases (u := fun p => (swapCounts p).2)
    (fun p hp => (phase_bounds p hp).1) dephased_rational
  have lower : Tendsto (fun p : Nat.Primes =>
      ((@gap p.val ⟨p.property⟩ (swap 0 1)) : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 1) := by
    have h := real.sub rational
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [five_le] with p hp
    change _ = (((swapCounts p).1 - (swapCounts p).2 : ℕ) : ℝ) / (p.val : ℝ) ^ 3
    rw [Nat.cast_sub (phase_bounds p hp).2, sub_div]
  refine ⟨real, rational, share (u := fun p => (swapCounts p).2)
    (v := fun p => (swapCounts p).1) rational real,
    share (u := fun p => (swapDephased p).2) (v := fun p => (swapDephased p).1)
      dephased_rational dephased_real, lower, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [five_le] with p hp
    let : Fact p.val.Prime := ⟨p.property⟩
    have ho := p.property.odd_of_ne_two (by omega)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (((gap_bound p.val ho).1 (swap 0 1)).2)) (pow_pos (prime_pos p) 3).le
  filter_upwards [five_le] with p hp
  let : Fact p.val.Prime := ⟨p.property⟩
  have ho := p.property.odd_of_ne_two (by omega)
  have lim : maximumGap p.val ≤ p.val ^ 3 := by
    refine (gap_bound p.val ho).2.trans ?_
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  rw [div_le_iff₀ (pow_pos (prime_pos p) 3), one_mul]
  exact_mod_cast lim

end

end Butson.Secant
