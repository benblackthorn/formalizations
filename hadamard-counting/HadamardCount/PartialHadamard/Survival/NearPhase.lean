/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.NearScore
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Step 2 of the proof of Lemma 4.3: (I2) near the origin

For a partial Hadamard matrix, `∑_j (c_j · θ)² = n ‖θ‖²`, so at most `(16/π²) n ‖θ‖²` phases
have `|c_j · θ| ≥ π/4`. If `n ≥ 2`, `k ≤ t` and `‖θ‖² ≤ 1200² k log n / n`,
these columns form a support of size at most `S_max`.
Under the hypotheses of `near_phase_of_netSum`, including `n ≥ 10^12` and
`2 ≤ k ≤ t ≤ c_* n / log n`, (I1) bounds their part of `∑_j (c_j · θ)²`.
This gives `Ψ_k(θ) ≥ κ n min(‖θ‖², 1)`.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

/-- For a partial Hadamard matrix, `∑_j (c_j · θ)² = n ‖θ‖²`. -/
theorem full_column_normSq {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsPartialHadamard k n A) (θ : Fin k → ℝ) :
    (∑ j, (columnPhase A θ j)^2) = (n : ℝ) * squaredNorm θ := by
  have hGram (i l : Fin k) : (∑ j, (A i j : ℝ) * (A l j : ℝ)) =
      if i = l then (n : ℝ) else 0 := by
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ => M i l) hA.2
    by_cases hil : i = l
    · have h' : (∑ j, A i j * A l j) = (n : ℤ) := by
        simpa [Matrix.mul_apply, Matrix.one_apply, hil] using h
      rw [ite_eq_left hil]
      exact_mod_cast h'
    · have h' : (∑ j, A i j * A l j) = (0 : ℤ) := by
        simpa [Matrix.mul_apply, Matrix.one_apply, hil] using h
      rw [ite_eq_right hil]
      exact_mod_cast h'
  have hExpansion (j : Fin n) : (columnPhase A θ j)^2 =
      ∑ i, ∑ l, ((A i j : ℝ) * (A l j : ℝ)) * (θ i * θ l) := by
    unfold columnPhase
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  calc
    (∑ j, (columnPhase A θ j)^2) = ∑ j, ∑ i, ∑ l, ((A i j : ℝ) * (A l j : ℝ)) *
        (θ i * θ l) := Finset.sum_congr rfl (fun j _ => hExpansion j)
    _ = ∑ i, ∑ l, ∑ j, ((A i j : ℝ) * (A l j : ℝ)) * (θ i * θ l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i, ∑ l, (if i = l then (n : ℝ) else 0) * (θ i * θ l) := by
      simp_rw [← Finset.sum_mul, hGram]
    _ = (n : ℝ) * squaredNorm θ := by
      unfold squaredNorm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [ite_mul, pow_two]

/-- For a partial Hadamard matrix, at most `(16/π²) n ‖θ‖²` columns have `|c_j · θ| ≥ π/4`.
Lemma 4.2 uses the same bound on the inner region. -/
theorem large_phase_card_le_of_gram {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) ℤ} (hA : IsPartialHadamard k n A)
    (θ : Fin k → ℝ) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, Real.pi / 4 ≤ |columnPhase A θ j|) :
    (S.card : ℝ) ≤ (16 / Real.pi^2) * ((n : ℝ) * squaredNorm θ) := by
  have hpi : 0 < Real.pi / 4 := by positivity
  have hsle : (S.card : ℝ) * (Real.pi / 4)^2 ≤ (n : ℝ) * squaredNorm θ := by
    rw [← full_column_normSq hA θ]
    calc
      (S.card : ℝ) * (Real.pi / 4)^2 = ∑ _ ∈ S, (Real.pi / 4)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (columnPhase A θ j)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [sq_abs] using pow_le_pow_left₀ hpi.le (hS j hj) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => sq_nonneg _)
  calc
    (S.card : ℝ) ≤ ((n : ℝ) * squaredNorm θ) / (Real.pi / 4)^2 :=
      (le_div_iff₀ (pow_pos hpi _)).2 hsle
    _ = _ := by ring

private theorem large_phase_support_le {k n t : ℕ} (hk : k ≤ t) (hn : 2 ≤ n)
    {A : Matrix (Fin k) (Fin n) ℤ} (hA : IsPartialHadamard k n A)
    (θ : Fin k → ℝ) (hθ : squaredNorm θ ≤ logRadiusSq n k) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun j => Real.pi / 4 ≤ |columnPhase A θ j|)).card ≤ maxSupportSize n t := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter (fun j => Real.pi / 4 ≤ |columnPhase A θ j|)
  change S.card ≤ _
  have hs := large_phase_card_le_of_gram hA θ S
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hco : 0 ≤ 16 / Real.pi^2 * (n : ℝ) := by positivity
  have hterm : (16 / Real.pi^2) * (n : ℝ) * logRadiusSq n k =
      (16 / Real.pi^2) * (1200 : ℝ)^2 * (k : ℝ) * Real.log (n : ℝ) := by
    unfold logRadiusSq
    field_simp
  have hbar : (S.card : ℝ) ≤
      (16 / Real.pi^2) * (1200 : ℝ)^2 * (t : ℝ) * Real.log (n : ℝ) := by
    calc
      (S.card : ℝ) ≤ (16 / Real.pi^2) * ((n : ℝ) * squaredNorm θ) := hs
      _ ≤ (16 / Real.pi^2) * (n : ℝ) * logRadiusSq n k := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hθ hco
      _ = _ := hterm
      _ ≤ _ := by
        have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ t) hlog0
        have h₁ := mul_le_mul_of_nonneg_left h' (by
          positivity : 0 ≤ 16 / Real.pi^2 * (1200 : ℝ)^2)
        simpa only [mul_assoc] using h₁
  unfold maxSupportSize
  by_cases h0 : S.card = 0
  · simp [h0]
  · exact (Nat.le_floor_iff' h0).2 hbar

/-- For `k ≤ t ≤ c_* n / log n`, the squared radius `1200² k log n / n` is at most `1`. -/
theorem logRadiusSq_le_one_of_height {n k t : ℕ} (hn : 2 ≤ n) (hk : k ≤ t)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ)) :
    logRadiusSq n k ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn1
  have ht' := (le_div_iff₀ hlog).1 ht
  have hk' : (k : ℝ) ≤ t := by exact_mod_cast hk
  have hkt := (mul_le_mul_of_nonneg_right hk' hlog.le).trans ht'
  unfold logRadiusSq
  refine (div_le_iff₀ hn0).2 ?_
  have h := mul_le_mul_of_nonneg_left hkt (by norm_num : (0 : ℝ) ≤ (1200 : ℝ)^2)
  norm_num [cStar] at h ⊢
  linarith

/-- Step 2 of the proof of Lemma 4.3: for `n ≥ 10^12` and `t ≤ c_* n / log n`, if a `k × n` partial
Hadamard matrix `A` with `2 ≤ k ≤ t` satisfies (I1), then `Ψ_k(θ) ≥ κ n min(‖θ‖², 1)` for every
`θ` with `‖θ‖² ≤ 1200² k log n / n`, whether or not `θ` lies in `𝓕_k`. -/
theorem near_phase_of_netSum {k n t : ℕ} (hn : columnThreshold ≤ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (hk : 2 ≤ k) (hkt : k ≤ t) {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsPartialHadamard k n A) (nets : SupportedNets n t) (he : NetSumLe nets A)
    (θ : Fin k → ℝ) (hθ : squaredNorm θ ≤ logRadiusSq n k) :
    kappa * (n : ℝ) * min (squaredNorm θ) 1 ≤ phaseSum A θ := by
  classical
  have hn2 : 2 ≤ n := by unfold columnThreshold at hn; omega
  let S := (Finset.univ : Finset (Fin n)).filter (fun j => Real.pi / 4 ≤ |columnPhase A θ j|)
  have hcard : S.card ≤ maxSupportSize n t := large_phase_support_le hkt hn2 hA θ hθ
  have hrestrict := restricted_column_normSq hA.1 nets hcard (Real.sqrt ((n : ℝ)/8))
    (fun hS _ hw => netSumLe_net_bound hn ht hk hA.1 nets he hS hcard hw) θ
  have hswap : (2 * Real.sqrt ((n : ℝ)/8))^2 = (n : ℝ)/2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hswap] at hrestrict
  let T := (Finset.univ : Finset (Fin n)) \ S
  have hdis : Disjoint S T := Finset.disjoint_sdiff
  have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have htotal := full_column_normSq hA θ
  rw [← hunion, Finset.sum_union hdis] at htotal
  have hremaining : (n : ℝ) / 2 * squaredNorm θ ≤ ∑ j ∈ T, (columnPhase A θ j)^2 := by
    linarith
  have hbound (j : Fin n) (hj : j ∈ T) :
      (1 / 4 : ℝ) * (columnPhase A θ j)^2 ≤ (Real.sin (columnPhase A θ j))^2 := by
    have hj' : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have habs : |columnPhase A θ j| ≤ Real.pi / 2 := by
      have hlim := lt_of_not_ge (show ¬ Real.pi / 4 ≤ |columnPhase A θ j| by
        simpa [S] using hj')
      linarith [Real.pi_pos]
    have hJ := Real.mul_abs_le_abs_sin habs
    have hp : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      linarith [Real.pi_lt_four]
    have hh := (mul_le_mul_of_nonneg_right hp (abs_nonneg (columnPhase A θ j))).trans hJ
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1/2) * |columnPhase A θ j|) hh 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    norm_num at hsq
    exact hsq
  have hp : (1 / 4 : ℝ) * ∑ j ∈ T, (columnPhase A θ j)^2 ≤ phaseSum A θ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j hj => hbound j hj)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => sq_nonneg _))
  calc
    kappa * (n : ℝ) * min (squaredNorm θ) 1 ≤ kappa * (n : ℝ) * squaredNorm θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by unfold kappa; positivity)
    _ ≤ (1/4 : ℝ) * ((n : ℝ)/2 * squaredNorm θ) := by
      unfold kappa
      have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (squaredNorm_nonneg θ)
      linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left hremaining (by norm_num)).trans hp

end HadamardCount.PartialHadamard
