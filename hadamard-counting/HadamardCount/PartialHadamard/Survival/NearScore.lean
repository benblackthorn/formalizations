/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.PartialHadamard
public import HadamardCount.PartialHadamard.Survival.NearEuclidean
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Step 2 of the proof of Lemma 4.3: (I1) bounds `A` on small supports

For `1 ≤ s ≤ n`, `log binom(n, s) ≤ s (1 + log(n / s))`.

Both bounds from (I1) assume a `k × n` sign matrix, `t ≤ c_* n / log n` and a support
with `1 ≤ |S| ≤ S_max`. If `n ≥ 10^12` and `k ≥ 2`, every net vector `v ∈ 𝒩_S`
satisfies `‖Av‖ ≤ √(n/8)`. If `n ≥ 2` and `k > 0`, then
`∑_{j∈S} (c_j · θ)² ≤ 2500 (max(t, 10) + |S| (1 + log(n / |S|))) ‖θ‖²`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The width threshold `n ≥ 10^12` for the small-support estimate used in the survival proof
(the exported Lemma 4.3 root uses `n ≥ 10^32`). -/
@[expose]
def columnThreshold : ℕ := 10^12

private theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x - 2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- `log binom(n, s) ≤ s (1 + log(n / s))` for `1 ≤ s ≤ n`. -/
theorem log_choose_le_entropy {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    Real.log (n.choose s : ℝ) ≤ (s : ℝ) * (1 + Real.log ((n : ℝ) / s)) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hchoose : (0 : ℝ) < (n.choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos hsn
  let x : ℝ := (s : ℝ) / n
  have hx : 0 < x := div_pos hsr hnr
  have hmono : (n.choose s : ℝ) * x^s ≤ (x + 1)^n := by
    rw [add_pow]
    simpa only [one_pow, mul_one, mul_comm] using
      (Finset.single_le_sum
        (f := fun j : ℕ => x^j * (1 : ℝ)^(n-j) * (n.choose j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (show s < n + 1 by omega)))
  have hbound := hmono.trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ x + 1) (Real.add_one_le_exp x) n)
  rw [← Real.exp_nat_mul] at hbound
  have hlog := (Real.log_le_iff_le_exp (mul_pos hchoose (pow_pos hx s))).2 hbound
  rw [Real.log_mul hchoose.ne' (pow_ne_zero _ hx.ne'), Real.log_pow] at hlog
  have hxmul : (n : ℝ) * x = (s : ℝ) := by dsimp [x]; field_simp
  have hinv : Real.log x = - Real.log ((n : ℝ) / s) := by
    rw [show x = ((n : ℝ) / s)⁻¹ by dsimp [x]; field_simp, Real.log_inv]
  rw [hxmul, hinv] at hlog
  linarith

/-- `log binom(n, s) ≤ 2 √(sn)` for `1 ≤ s ≤ n`. -/
theorem log_choose_le_twice_sqrt_mul {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    Real.log (n.choose s : ℝ) ≤ 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := log_choose_le_entropy hs hsn
  have hsqrt := log_le_twice_sqrt (div_pos hnr hsr)
  have hp := mul_le_mul_of_nonneg_left hsqrt hsr.le
  have he : (s : ℝ) * Real.sqrt ((n : ℝ) / s) = Real.sqrt ((s : ℝ) * n) := by
    have hr : (s : ℝ) * n = (s : ℝ)^2 * ((n : ℝ) / s) := by field_simp
    rw [hr, Real.sqrt_mul (sq_nonneg (s : ℝ)), Real.sqrt_sq hsr.le]
  nlinarith [hsr.le]

theorem maxSupportSize_real_le {n t : ℕ} (hn : 2 ≤ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ)) :
    (maxSupportSize n t : ℝ) ≤ (n : ℝ) / 10^12 := by
  have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (log_nat_ge_half_of_two_le hn)
  have ht' := (le_div_iff₀ hlog).1 ht
  have hpi : (16 / Real.pi^2 : ℝ) * (1200 : ℝ)^2 ≤ 3000000 := by
    have hp := Real.pi_gt_three
    have hsq : (9 : ℝ) ≤ Real.pi^2 := by nlinarith [sq_nonneg (Real.pi - 3)]
    have hd : (0 : ℝ) < Real.pi^2 := pow_pos Real.pi_pos _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).2
    norm_num
    nlinarith
  unfold maxSupportSize
  refine (Nat.floor_le (by positivity)).trans ?_
  calc
    16 / Real.pi^2 * (1200 : ℝ)^2 * (t : ℝ) * Real.log (n : ℝ) =
        (16 / Real.pi^2 * (1200 : ℝ)^2) * ((t : ℝ) * Real.log (n : ℝ)) := by ring
    _ ≤ 3000000 * (cStar * (n : ℝ)) :=
      mul_le_mul hpi ht' (by positivity) (by norm_num)
    _ ≤ (n : ℝ) / 10^12 := by
      norm_num [cStar]; linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem net_row_score_le {k n t : ℕ}
    {A : Matrix (Fin k) (Fin n) ℤ} (hA : IsSignMatrix k n A) (hk : 2 ≤ k)
    (nets : SupportedNets n t) (he : NetSumLe nets A)
    {S : Finset (Fin n)} (hS : 1 ≤ S.card) (hcap : S.card ≤ maxSupportSize n t)
    {w : Fin n → ℝ} (hw : w ∈ nets.points S) :
    squaredNorm (fun i => rowDot A i w) ≤
      (S.card : ℝ) + 100 * ((Real.log netSumGrowth + 1) * (max t 10 : ℝ) +
        Real.log (maxSupportSize n t : ℝ) + (S.card : ℝ) * Real.log 5 +
          Real.log (n.choose S.card : ℝ)) := by
  classical
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hside : (0 : ℝ) < maxSupportSize n t := by
    exact_mod_cast (show 0 < maxSupportSize n t by omega)
  have hc : (0 : ℝ) < n.choose S.card := by exact_mod_cast Nat.choose_pos hs
  have hmem : S ∈ netSumSupports n t :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS, hcap⟩
  have hterm : netSumWeight n t S.card * Real.exp (beta * netSumScore A w) ≤
    netSumAtDepth nets A := by
    have hi := Finset.single_le_sum (s := nets.points S)
      (f := fun v => netSumWeight n t S.card * Real.exp (beta * netSumScore A v))
      (fun v _ => mul_nonneg (netSumWeight_nonneg _ _ _) (Real.exp_nonneg _)) hw
    have hj := Finset.single_le_sum (s := netSumSupports n t)
      (f := fun T => ∑ v ∈ nets.points T,
        netSumWeight n t T.card * Real.exp (beta * netSumScore A v))
      (fun T _ => Finset.sum_nonneg (fun v _ =>
        mul_nonneg (netSumWeight_nonneg _ _ _) (Real.exp_nonneg _))) hmem
    exact hi.trans hj
  have hg : netSumAtDepth nets A ≤ Real.exp ((Real.log netSumGrowth + 1) * (max t 10 : ℝ)) := by
    simpa [NetSumLe, netSum, (show k ≠ 1 by omega)] using he
  let D : ℝ := (maxSupportSize n t : ℝ) * ((5 : ℝ)^S.card * (n.choose S.card : ℝ))
  have hD : 0 < D := by dsimp [D]; positivity
  have hwgt : netSumWeight n t S.card = 1 / D := by
    unfold netSumWeight D
    ring
  have hl := (Real.log_le_iff_le_exp
    (mul_pos (one_div_pos.mpr hD) (Real.exp_pos (beta * netSumScore A w)))).2
      (by rw [← hwgt]; exact hterm.trans hg)
  rw [Real.log_mul (one_div_ne_zero hD.ne') (Real.exp_ne_zero _),
    Real.log_div one_ne_zero hD.ne', Real.log_one, zero_sub, Real.log_exp] at hl
  have hlogD : Real.log D = Real.log (maxSupportSize n t : ℝ) +
      (S.card : ℝ) * Real.log 5 + Real.log (n.choose S.card : ℝ) := by
    unfold D
    rw [Real.log_mul hside.ne' (mul_ne_zero (by positivity) hc.ne'),
      Real.log_mul (by positivity) hc.ne', Real.log_pow]
    ring
  rw [hlogD] at hl
  let i₀ : Fin k := ⟨0, by omega⟩
  have hgap : squaredNorm (fun i => rowDot A i w) =
      (rowDot A i₀ w)^2 + netSumScore A w := by
    have hn (i : Fin k) : i.val = 0 ↔ i = i₀ :=
      ⟨fun h => Fin.ext h, fun h => by simp [h, i₀]⟩
    have heq : netSumScore A w =
        ∑ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, (rowDot A i w)^2 := by
      unfold netSumScore
      rw [← Finset.filter_ne', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hz : i = i₀ <;> simp [hn, hz]
    simpa only [squaredNorm, heq] using
      (Finset.add_sum_erase Finset.univ (fun i => (rowDot A i w)^2) (Finset.mem_univ i₀)).symm
  have hfirst := rowDot_sq_bound hA i₀ w (nets.unit S w hw).2
  rw [(nets.unit S w hw).1, mul_one] at hfirst
  rw [hgap]
  norm_num [beta] at hl
  linarith

private theorem explicit_net_bound {n t s : ℕ} (hn : columnThreshold ≤ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (hs : 1 ≤ s) (hcap : s ≤ maxSupportSize n t) (hsn : s ≤ n) :
    (s : ℝ) + 100 * ((Real.log netSumGrowth + 1) * (max t 10 : ℝ) +
      Real.log (maxSupportSize n t : ℝ) + (s : ℝ) * Real.log 5 +
        Real.log (n.choose s : ℝ)) ≤ (n : ℝ) / 8 := by
  have hn' : (10^12 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 10^12 ≤ n from hn)
  have hn2 : 2 ≤ n := by unfold columnThreshold at hn; omega
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht' := (le_div_iff₀ (lt_of_lt_of_le (by norm_num) (log_nat_ge_half_of_two_le hn2))).1 ht
  have htt : (t : ℝ) * (1 / 2) ≤ cStar * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (log_nat_ge_half_of_two_le hn2) ht0).trans ht'
  have hmax : (max t 10 : ℝ) ≤ (n : ℝ) / 10^10 := by
    have hh : (max t 10 : ℝ) ≤ (t : ℝ) + 10 := by
      exact_mod_cast (show max t 10 ≤ t + 10 by omega)
    norm_num [cStar] at htt
    linarith
  have hg : Real.log netSumGrowth + 1 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < netSumGrowth by norm_num [netSumGrowth])
    norm_num [netSumGrowth] at h ⊢
    linarith
  have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
  have hs' : (s : ℝ) ≤ (n : ℝ) / 10^12 :=
    (Nat.cast_le.mpr hcap).trans (maxSupportSize_real_le hn2 ht)
  have hside : (0 : ℝ) < maxSupportSize n t := by
    exact_mod_cast (show 0 < maxSupportSize n t by omega)
  have hlog : Real.log (maxSupportSize n t : ℝ) ≤ 2 * (n : ℝ) / 10^6 := by
    have hsr : (maxSupportSize n t : ℝ) ≤ (n : ℝ) :=
      (maxSupportSize_real_le hn2 ht).trans (by linarith)
    have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 10^6 := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn')]
    have hh := (Real.log_le_log_iff hside hn0).2 hsr
    linarith [log_le_twice_sqrt hn0]
  have hchoose : Real.log (n.choose s : ℝ) ≤ 2 * (n : ℝ) / 10^6 := by
    have h := log_choose_le_twice_sqrt_mul hs hsn
    have hsqrt : Real.sqrt ((s : ℝ) * n) ≤ (n : ℝ) / 10^6 := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hs' hn0.le]
    linarith
  have hmax0 : (0 : ℝ) ≤ max (t : ℝ) 10 :=
    (by norm_num : (0 : ℝ) ≤ 10).trans (le_max_right _ _)
  have hm := mul_le_mul hg hmax hmax0 (by norm_num : (0 : ℝ) ≤ 3)
  have hm5 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) s)
  norm_num at hm hm5 hlog hchoose hs' ⊢
  linarith

/-- If `n ≥ 10^12`, `t ≤ c_* n / log n`, and a sign matrix `A` with at least two rows satisfies
(I1), then `‖Av‖ ≤ √(n/8)` for every net vector `v ∈ 𝒩_S` with `1 ≤ |S| ≤ S_max`. -/
theorem netSumLe_net_bound {k n t : ℕ} (hn : columnThreshold ≤ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ)) (hk : 2 ≤ k)
    {A : Matrix (Fin k) (Fin n) ℤ} (hA : IsSignMatrix k n A)
    (nets : SupportedNets n t) (he : NetSumLe nets A)
    {S : Finset (Fin n)} (hS : 1 ≤ S.card) (hcap : S.card ≤ maxSupportSize n t)
    {w : Fin n → ℝ} (hw : w ∈ nets.points S) :
    coordinateNorm (fun i => rowDot A i w) ≤ Real.sqrt ((n : ℝ) / 8) := by
  apply Real.sqrt_le_sqrt
  exact (net_row_score_le hA hk nets he hS hcap hw).trans
    (explicit_net_bound hn ht hS hcap (by simpa using Finset.card_le_univ S))

/-- The inner-region bound used in Lemma 4.2. Assume that a `k × n` sign matrix satisfies
(I1), with `n ≥ 2`, `k > 0` and `t ≤ c_* n / log n`. For `1 ≤ |S| ≤ S_max`,
`∑_{j∈S} (c_j · θ)² ≤ 2500 (max(t, 10) + |S| (1 + log(n / |S|))) ‖θ‖²`. -/
theorem restricted_column_normSq_of_netSumLe {n k t : ℕ}
    (hn : 2 ≤ n) (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (hk : 0 < k) {A : Matrix (Fin k) (Fin n) ℤ} (hA : IsSignMatrix k n A)
    (nets : SupportedNets n t) (he : NetSumLe nets A)
    {S : Finset (Fin n)} (hS : 1 ≤ S.card) (hcap : S.card ≤ maxSupportSize n t)
    (θ : Fin k → ℝ) :
    (∑ j ∈ S, (columnPhase A θ j)^2) ≤
      (2500 : ℝ) * ((max t 10 : ℝ) + (S.card : ℝ) *
        (1 + Real.log ((n : ℝ) / S.card))) * squaredNorm θ := by
  have hsn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hsr : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsr0 : (0 : ℝ) < S.card := by linarith
  have hside0 : (0 : ℝ) < maxSupportSize n t := by
    exact_mod_cast (show 0 < maxSupportSize n t by omega)
  have hsle : (S.card : ℝ) ≤ n := by exact_mod_cast hsn
  have hln0 : 0 ≤ Real.log ((n : ℝ) / S.card) :=
    Real.log_nonneg ((one_le_div hsr0).2 hsle)
  let F := (S.card : ℝ) * (1 + Real.log ((n : ℝ) / S.card))
  have hF : (S.card : ℝ) ≤ F := by
    dsimp [F]
    nlinarith [mul_nonneg hsr0.le hln0]
  have hF0 : 0 ≤ F := hsr0.le.trans hF
  have hlogm : Real.log (maxSupportSize n t : ℝ) ≤ F := by
    have hside : (maxSupportSize n t : ℝ) ≤ n := (maxSupportSize_real_le hn ht).trans (by linarith)
    have hlog := Real.log_le_log hside0 hside
    have hlogn : Real.log (n : ℝ) = Real.log (S.card : ℝ) +
        Real.log ((n : ℝ) / S.card) := by
      rw [Real.log_div hnr.ne' hsr0.ne']
      ring
    have hlogs := Real.log_le_sub_one_of_pos hsr0
    unfold F
    rw [hlogn] at hlog
    nlinarith [mul_le_mul_of_nonneg_right hsr hln0]
  have hlog5 : (S.card : ℝ) * Real.log 5 ≤ 4 * F := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    have h' := mul_le_mul_of_nonneg_left hh hsr0.le
    linarith
  have hg : Real.log netSumGrowth + 1 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < netSumGrowth by norm_num [netSumGrowth])
    norm_num [netSumGrowth] at h ⊢
    linarith
  have hmax0 : (0 : ℝ) ≤ max (t : ℝ) 10 :=
    (by norm_num : (0 : ℝ) ≤ 10).trans (le_max_right _ _)
  let B : ℝ := Real.sqrt (625 * ((max t 10 : ℝ) + F))
  have hB : ∀ v ∈ nets.points S, coordinateNorm (fun i => rowDot A i v) ≤ B := by
    intro v hv
    apply Real.sqrt_le_sqrt
    by_cases hk₁ : k = 1
    · subst k
      have hhh := rowDot_sq_bound hA (0 : Fin 1) v (nets.unit S v hv).2
      rw [(nets.unit S v hv).1, mul_one] at hhh
      simpa only [squaredNorm, Fin.sum_univ_one] using
        hhh.trans (show (S.card : ℝ) ≤ 625 * ((max t 10 : ℝ) + F) by
          linarith [hmax0])
    · have h := net_row_score_le hA (show 2 ≤ k by omega) nets he hS hcap hv
      have ha := mul_le_mul_of_nonneg_right hg hmax0
      have hb := log_choose_le_entropy hS hsn
      change Real.log (n.choose S.card : ℝ) ≤ F at hb
      exact h.trans (by linarith [hmax0])
  have hSQ : (2 * B)^2 = 2500 * ((max t 10 : ℝ) + F) := by
    unfold B
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← hSQ]
  exact restricted_column_normSq hA nets hcap B (fun _ => hB) θ

end HadamardCount.PartialHadamard
