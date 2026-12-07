/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.StoppedProcess

/-!
# Step 3 of the proof of Lemma 4.3: iterating the moment recursion

For `n ≥ 0` and `r ≥ 1`, `phaseMoment_iterated` starts from the height-one bound
`f_1 ≤ e^(-13n/100000 · phasePenalty θ 1)`. Given the one-step bounds, it gives
`f_r ≤ (r + 1) 3^r e^(-13n/100000 · phasePenalty θ r)`. The penalty is the sum of squares of
the first `r` angles capped at `1`, with value `1` if any of them exceeds `1/8` in absolute value.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The exponent factor of the iterated bound: `1` if some `θ_j` with `j < m` has
`|θ_j| > 1/8`, and `min(∑_{j<m} θ_j², 1)` otherwise. -/
@[expose]
noncomputable def phasePenalty (θ : ℕ → ℝ) (m : ℕ) : ℝ := by
  classical
  exact if ∃ j : ℕ, j < m ∧ 1 / 8 < |θ j| then 1 else
    min (∑ j ∈ Finset.range m, (θ j)^2) 1

theorem phasePenalty_le_one (θ : ℕ → ℝ) (m : ℕ) : phasePenalty θ m ≤ 1 := by
  classical
  unfold phasePenalty
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem phasePenalty_succ_small (θ : ℕ → ℝ) (m : ℕ) (h : |θ m| ≤ 1 / 8) :
    phasePenalty θ (m + 1) ≤ phasePenalty θ m + (θ m)^2 := by
  classical
  by_cases hlarge : ∃ j : ℕ, j < m ∧ 1 / 8 < |θ j|
  · have hm : phasePenalty θ m = 1 := by rw [phasePenalty, ite_eq_left hlarge]
    rw [hm]
    linarith [phasePenalty_le_one θ (m + 1), sq_nonneg (θ m)]
  · have hs : ¬ ∃ j : ℕ, j < m + 1 ∧ 1 / 8 < |θ j| := by
      rintro ⟨j, hj, hj'⟩
      by_cases he : j = m
      · subst j
        exact not_lt_of_ge h hj'
      · exact hlarge ⟨j, by omega, hj'⟩
    simp only [phasePenalty, hlarge, hs, ite_false, Finset.sum_range_succ]
    by_cases hS : (∑ j ∈ Finset.range m, (θ j)^2) ≤ (1 : ℝ)
    · rw [min_eq_left hS]
      exact min_le_left _ _
    · rw [min_eq_right (le_of_not_ge hS)]
      linarith [min_le_right ((∑ j ∈ Finset.range m, (θ j)^2) + (θ m)^2) (1 : ℝ),
        sq_nonneg (θ m)]

theorem phasePenalty_succ_large (θ : ℕ → ℝ) (m : ℕ) (h : (1 / 8 : ℝ) < |θ m|) :
    phasePenalty θ (m + 1) = 1 := by
  classical
  have hp : ∃ j : ℕ, j < m + 1 ∧ 1 / 8 < |θ j| := ⟨m, Nat.lt_succ_self m, h⟩
  rw [phasePenalty, ite_eq_left hp]

private theorem phaseEnvelope_step_small (f : ℕ → ℝ) (θ : ℕ → ℝ) (n : ℝ)
    (hn : 0 ≤ n)
    (m : ℕ) (ha : |θ m| ≤ 1 / 8)
    (hprev : f m ≤ ((m : ℝ) + 1) * (3 : ℝ)^m *
      Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ m))
    (hstep : f (m + 1) ≤ 3 * Real.exp (-(1 / 250 : ℝ) * n * (θ m)^2) * f m +
      3 * Real.exp (-(3 / 1250 : ℝ) * n)) :
    f (m + 1) ≤ ((m : ℝ) + 2) * (3 : ℝ)^(m + 1) *
      Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ (m + 1)) := by
  let q : ℝ := Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ (m + 1))
  have hp := phasePenalty_succ_small θ m ha
  have hsmall :
      -(1 / 250 : ℝ) * n * (θ m)^2 - (13 / 100000 : ℝ) * n * phasePenalty θ m ≤
        -(13 / 100000 : ℝ) * n * phasePenalty θ (m + 1) := by
    have h := mul_le_mul_of_nonneg_left hp hn
    nlinarith [mul_nonneg hn (sq_nonneg (θ m))]
  have he : Real.exp (-(1 / 250 : ℝ) * n * (θ m)^2) *
      Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ m) ≤ q := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htail : Real.exp (-(3 / 1250 : ℝ) * n) ≤ q := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (phasePenalty_le_one θ (m + 1)) hn
    nlinarith
  have h3 : (3 : ℝ) ≤ (3 : ℝ)^(m+1) :=
    by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 1 ≤ m+1 by omega)
  have hg : (3 : ℝ) * Real.exp (-(3 / 1250 : ℝ) * n) ≤ (3 : ℝ)^(m+1) * q :=
    mul_le_mul h3 htail (Real.exp_nonneg _) (by positivity)
  calc
    f (m + 1) ≤ 3 * Real.exp (-(1 / 250 : ℝ) * n * (θ m)^2) * f m +
        3 * Real.exp (-(3 / 1250 : ℝ) * n) := hstep
    _ ≤ 3 * Real.exp (-(1 / 250 : ℝ) * n * (θ m)^2) *
        (((m : ℝ) + 1) * (3 : ℝ)^m *
          Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ m))
        + (3 : ℝ)^(m+1) * q :=
      add_le_add (mul_le_mul_of_nonneg_left hprev (by positivity)) hg
    _ = (((m : ℝ) + 1) * (3 : ℝ)^(m+1)) *
        (Real.exp (-(1 / 250 : ℝ) * n * (θ m)^2) *
          Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ m))
        + (3 : ℝ)^(m+1) * q := by rw [pow_succ]; ring
    _ ≤ (((m : ℝ) + 1) * (3 : ℝ)^(m+1)) * q + (3 : ℝ)^(m+1) * q :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl
    _ = _ := by ring

/-- Let `n ≥ 0`, `r ≥ 1` and `p_m = phasePenalty θ m`. Assume
`f_1 ≤ e^(-13n/100000 · p_1)`. For each `1 ≤ m < r`, assume
`f_{m+1} ≤ 3 e^(-n θ_m² / 250) f_m + 3 e^(-3n/1250)` if `|θ_m| ≤ 1/8`, and
`f_{m+1} ≤ 3 e^(-13n/100000)` if `|θ_m| > 1/8`. Then
`f_r ≤ (r + 1) 3^r e^(-13n/100000 · p_r)`. -/
theorem phaseMoment_iterated (f : ℕ → ℝ) (θ : ℕ → ℝ) (n : ℝ) (hn : 0 ≤ n)
    (r : ℕ) (hr : 1 ≤ r)
    (hbase : f 1 ≤ Real.exp (-(13 / 100000 : ℝ) * n * phasePenalty θ 1))
    (hsmall : ∀ m, 1 ≤ m → m < r → |θ m| ≤ 1 / 8 →
      f (m+1) ≤ 3 * Real.exp (-(1 / 250 : ℝ) * n * (θ m)^2) * f m +
        3 * Real.exp (-(3 / 1250 : ℝ) * n))
    (hlarge : ∀ m, 1 ≤ m → m < r → (1 / 8 : ℝ) < |θ m| →
      f (m+1) ≤ 3 * Real.exp (-(13 / 100000 : ℝ) * n)) :
    f r ≤ ((r : ℝ) + 1) * (3 : ℝ)^r * Real.exp
      (-(13 / 100000 : ℝ) * n * phasePenalty θ r) := by
  have h : ∀ m : ℕ, 1 ≤ m → m ≤ r →
      f m ≤ ((m : ℝ) + 1) * (3 : ℝ)^m * Real.exp
        (-(13 / 100000 : ℝ) * n * phasePenalty θ m) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm hmr
      by_cases h0 : m = 0
      · subst m
        exact hbase.trans (by
          simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (1 + 1) * 3^1 by norm_num)
            (Real.exp_nonneg (-(13 / 100000 : ℝ) * n * phasePenalty θ 1)))
      · have hm' : 1 ≤ m := by omega
        have hmr' : m < r := by omega
        by_cases ha : |θ m| ≤ 1 / 8
        · have hp := phaseEnvelope_step_small f θ n hn m ha (ih hm' (by omega))
            (hsmall m hm' hmr' ha)
          norm_num [Nat.cast_succ, add_assoc] at hp ⊢
          exact hp
        · have hs := hlarge m hm' hmr' (lt_of_not_ge ha)
          rw [phasePenalty_succ_large θ m (lt_of_not_ge ha), mul_one]
          exact hs.trans (mul_le_mul_of_nonneg_right (by
            have hp : (3 : ℝ) ≤ (3 : ℝ)^(m+1) := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
                (show 1 ≤ m+1 by omega)
            have hcast : (1 : ℝ) ≤ ((m+1 : ℕ):ℝ)+1 := by
              linarith [Nat.cast_nonneg (α := ℝ) (m+1)]
            calc
              (3 : ℝ) ≤ (3 : ℝ)^(m+1) := hp
              _ ≤ (((m+1 : ℕ):ℝ)+1) * (3 : ℝ)^(m+1) := by
                simpa using mul_le_mul_of_nonneg_right hcast (by
                  positivity : 0 ≤ (3 : ℝ)^(m+1)))
            (Real.exp_nonneg _))
  exact h r hr le_rfl

end HadamardCount.PartialHadamard
