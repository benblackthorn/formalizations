/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt

/-!
# Moments over the extensions of a matrix

Averages over the sign vectors orthogonal to every row of `A` (`extensionAverage`). On
any nonempty finite set of sign vectors, the bound `E[e^(x·v)] ≤ 3 e^(‖v‖²)` for
`‖v‖_∞ ≤ 1` gives two bounds for `‖w‖ ≤ 1`. The tail satisfies
`P(|x · w| > u) ≤ 6 e^(-u²/8)` for `u ≥ 0`. The exponential moment of the square satisfies
`E[e^((x·w)²/100)] ≤ 11/5`.
-/

public section

namespace HadamardCount.PartialHadamard

/-- The sign of a Boolean has absolute value `1`. -/
@[simp] theorem abs_extensionSign_real (b : Bool) : |(extensionSign b : ℝ)| = 1 := by
  cases b <;> norm_num [extensionSign]

/-- Averages over a finite set are monotone. -/
private theorem uniformAverage_mono {α : Type*} (S : Finset α)
    {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    uniformAverage S f ≤ uniformAverage S g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem uniformAverage_const {α : Type*} (S : Finset α)
    (hS : S.Nonempty) (a : ℝ) : uniformAverage S (fun _ => a) = a := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  simp [uniformAverage, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

private theorem uniformAverage_add {α : Type*} (S : Finset α)
    (f g : α → ℝ) :
    uniformAverage S (fun x => f x + g x) = uniformAverage S f + uniformAverage S g := by
  simp [uniformAverage, Finset.sum_add_distrib, add_div]

private theorem uniformAverage_smul {α : Type*} (S : Finset α) (a : ℝ)
    (f : α → ℝ) : uniformAverage S (fun x => a * f x) = a * uniformAverage S f := by
  unfold uniformAverage
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem uniformAverage_div {α : Type*} (S : Finset α) (a : ℝ)
    (f : α → ℝ) : uniformAverage S (fun x => f x / a) = uniformAverage S f / a := by
  unfold uniformAverage
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ac_rfl

private theorem uniformAverage_sum {α ι : Type*} (S : Finset α) (T : Finset ι)
    (f : ι → α → ℝ) :
    uniformAverage S (fun x => ∑ j ∈ T, f j x) =
      ∑ j ∈ T, uniformAverage S (f j) := by
  unfold uniformAverage
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem extensionDot_neg {n : ℕ} (x : Fin n → Bool) (v : Fin n → ℝ) :
    extensionDot x (fun j => -v j) = -extensionDot x v := by
  simp [extensionDot, Finset.sum_neg_distrib]

private theorem squaredNorm_neg {n : ℕ} (v : Fin n → ℝ) :
    squaredNorm (fun j => -v j) = squaredNorm v := by
  simp [squaredNorm]

/-- On a nonempty finite set of sign vectors, if `E[e^(x·v)] ≤ 3 e^(‖v‖²)` whenever
`‖v‖_∞ ≤ 1`, then `P(|x · w| > u) ≤ 6 e^(-u²/8)` for `‖w‖ ≤ 1` and `u ≥ 0`. -/
theorem extensionTail_of_mgf {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hmgf : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      uniformAverage S (fun x => Real.exp (extensionDot x v)) ≤
        3 * Real.exp (squaredNorm v))
    (w : Fin n → ℝ) (hw : squaredNorm w ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    uniformAverage S (fun x => if u < |extensionDot x w| then 1 else 0) ≤
      6 * Real.exp (-(u ^ 2) / 8) := by
  by_cases hzero : u = 0
  · subst u
    calc
      _ ≤ uniformAverage S (fun _ => (1 : ℝ)) := by
        apply uniformAverage_mono
        intro x hx
        split <;> norm_num
      _ = 1 := uniformAverage_const S hS 1
      _ ≤ _ := by norm_num
  have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hzero)
  let z : Fin n → ℝ := fun j => (u / 4) * w j
  let v : Fin n → ℝ := fun j => if |z j| ≤ 1 then z j else 0
  have hv : ∀ j, |v j| ≤ 1 := by
    intro j
    dsimp [v]
    split <;> simp_all
  have hv_sq : squaredNorm v ≤ u ^ 2 / 16 := by
    calc
      squaredNorm v ≤ squaredNorm z := by
        unfold squaredNorm
        apply Finset.sum_le_sum
        intro j hj
        dsimp [v]
        split <;> simp [sq_nonneg]
      _ = (u / 4) ^ 2 * squaredNorm w := by
        simp [squaredNorm, z, mul_pow, Finset.mul_sum]
      _ ≤ u ^ 2 / 16 := by
        calc
          _ ≤ (u / 4) ^ 2 * 1 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = _ := by ring
  have hdiff (x : Fin n → Bool) :
      |(u / 4) * extensionDot x w - extensionDot x v| ≤ u ^ 2 / 16 := by
    have hdot : (u / 4) * extensionDot x w = extensionDot x z := by
      unfold extensionDot z
      simp only [Finset.mul_sum]
      congr 1
      ext j
      ring
    rw [hdot]
    have hsub : extensionDot x z - extensionDot x v =
        ∑ j, (extensionSign (x j) : ℝ) * (z j - v j) := by
      simp [extensionDot, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    calc
      _ ≤ ∑ j : Fin n, |(extensionSign (x j) : ℝ) * (z j - v j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, (z j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [abs_mul, abs_extensionSign_real, one_mul, v]
        split
        · simp [sq_nonneg]
        · rename_i h
          have h' : 1 < |z j| := lt_of_not_ge h
          rw [sub_zero, ← sq_abs]
          nlinarith [mul_nonneg (abs_nonneg (z j)) (sub_nonneg.mpr h'.le)]
      _ = (u / 4) ^ 2 * squaredNorm w := by
        simp [squaredNorm, z, mul_pow, Finset.mul_sum]
      _ ≤ u ^ 2 / 16 := by
        calc
          _ ≤ (u / 4) ^ 2 * 1 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = _ := by ring
  have htest (x : Fin n → Bool) :
      (if u < |extensionDot x w| then 1 else 0 : ℝ) ≤
        (Real.exp (extensionDot x v) + Real.exp (-extensionDot x v)) /
          Real.exp (3 * u ^ 2 / 16) := by
    split
    · rename_i h
      have habs : u ^ 2 / 4 < |(u / 4) * extensionDot x w| := by
        rw [abs_mul, abs_of_pos (div_pos hupos (by norm_num))]
        nlinarith [mul_lt_mul_of_pos_left h (div_pos hupos (by norm_num : (0 : ℝ) < 4))]
      have hsum : |(u / 4) * extensionDot x w| ≤
          |(u / 4) * extensionDot x w - extensionDot x v| + |extensionDot x v| := by
        have hb := abs_add_le ((u / 4) * extensionDot x w - extensionDot x v)
          (extensionDot x v)
        rwa [sub_add_cancel] at hb
      have hlarge : 3 * u ^ 2 / 16 < |extensionDot x v| := by
        linarith [hdiff x]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      rw [one_mul]
      rcases le_or_gt 0 (extensionDot x v) with ha | ha
      · rw [abs_of_nonneg ha] at hlarge
        exact (Real.exp_le_exp.mpr hlarge.le).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_neg ha] at hlarge
        exact (Real.exp_le_exp.mpr hlarge.le).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    · positivity
  have hvneg : ∀ j, |(-v j : ℝ)| ≤ 1 := fun j => by simpa using hv j
  have hm₁ := hmgf v hv
  have hm₂ := hmgf (fun j => -v j) hvneg
  rw [squaredNorm_neg] at hm₂
  simp only [extensionDot_neg] at hm₂
  calc
    _ ≤ uniformAverage S
        (fun x => (Real.exp (extensionDot x v) + Real.exp (-extensionDot x v)) /
          Real.exp (3 * u ^ 2 / 16)) := uniformAverage_mono S (fun x _ => htest x)
    _ ≤ (6 * Real.exp (squaredNorm v)) / Real.exp (3 * u ^ 2 / 16) := by
        rw [uniformAverage_div, uniformAverage_add]
        apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
        linarith
    _ ≤ (6 * Real.exp (u ^ 2 / 16)) / Real.exp (3 * u ^ 2 / 16) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hv_sq) (by norm_num)) (Real.exp_pos _).le
    _ = _ := by
        rw [mul_div_assoc, ← Real.exp_sub]
        congr 2
        ring

private theorem exp_step_telescope (β : ℝ) (L : ℕ) :
    1 + (Real.exp β - 1) * ∑ j ∈ Finset.range L, Real.exp (β * (j : ℝ)) =
      Real.exp (β * (L : ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, Nat.cast_succ, mul_add, mul_one,
      Real.exp_add]
    ring

private theorem exp_le_step_envelope (β : ℝ) (hβ : 0 ≤ β) {q : ℝ}
    (L : ℕ) (hq : q ≤ (L : ℝ)) :
    Real.exp (β * q) ≤ 1 + (Real.exp β - 1) *
       ∑ j ∈ Finset.range L, (if (j : ℝ) < q then Real.exp (β * (j : ℝ)) else 0) := by
  induction L with
  | zero =>
    simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hq ⊢
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hq)
  | succ L ih =>
    by_cases h : q ≤ (L : ℝ)
    · rw [Finset.sum_range_succ, ite_eq_right (not_lt.mpr h), add_zero]
      exact ih h
    · have heq :
          (∑ j ∈ Finset.range L.succ,
            (if (j : ℝ) < q then Real.exp (β * (j : ℝ)) else 0)) =
          ∑ j ∈ Finset.range L.succ, Real.exp (β * (j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : (j : ℝ) ≤ L := by
          exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        simp [lt_of_le_of_lt hj' (lt_of_not_ge h)]
      rw [heq, exp_step_telescope]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hβ)

private theorem exp_geom_bound (L : ℕ) :
    (∑ j ∈ Finset.range L, Real.exp (((1 : ℝ) / 100 - 1 / 8) * (j : ℝ))) ≤
      (223 : ℝ) / 23 := by
  let r := Real.exp ((1 : ℝ) / 100 - 1 / 8)
  have hrpos : 0 < r := Real.exp_pos _
  have hr : r ≤ (200 : ℝ) / 223 := by
    dsimp [r]
    rw [show (1 : ℝ) / 100 - 1 / 8 = -(23 / 200) by norm_num, Real.exp_neg]
    have he : (223 : ℝ) / 200 ≤ Real.exp (23 / 200) := by
      linarith [Real.add_one_le_exp (23 / 200 : ℝ)]
    have hinv := inv_le_inv₀ (Real.exp_pos (23 / 200))
      (by norm_num : (0 : ℝ) < 223 / 200)
    simpa using (hinv.mpr he)
  have hsum : (∑ j ∈ Finset.range L, r ^ j) * (1 - r) = 1 - r ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hgeom : (∑ j ∈ Finset.range L, r ^ j) ≤ (223 : ℝ) / 23 := by
    have hs0 : 0 ≤ ∑ j ∈ Finset.range L, r ^ j :=
      Finset.sum_nonneg (fun i _ => pow_nonneg hrpos.le i)
    have hh : (∑ j ∈ Finset.range L, r ^ j) * (23 / 223) ≤ 1 := by
      calc
        _ ≤ (∑ j ∈ Finset.range L, r ^ j) * (1 - r) :=
          mul_le_mul_of_nonneg_left (by linarith) hs0
        _ = 1 - r ^ L := hsum
        _ ≤ 1 := sub_le_self _ (pow_nonneg hrpos.le _)
    linarith
  simp only [r, ← Real.exp_nat_mul] at hgeom
  simpa [mul_comm] using hgeom

/-- Under the same hypothesis, `E[e^((x·w)²/100)] ≤ 11/5` for `‖w‖ ≤ 1`. -/
theorem extensionSquareMoment_of_mgf {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hmgf : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      uniformAverage S (fun x => Real.exp (extensionDot x v)) ≤
        3 * Real.exp (squaredNorm v))
    (w : Fin n → ℝ) (hw : squaredNorm w ≤ 1) :
    uniformAverage S (fun x => Real.exp ((1 / 100 : ℝ) * (extensionDot x w) ^ 2)) ≤
      (11 / 5 : ℝ) := by
  classical
  let β : ℝ := 1 / 100
  have hβ : 0 ≤ β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  have hcoef0 : 0 ≤ Real.exp β - 1 := by
    linarith [(Real.one_le_exp_iff).mpr hβ]
  have hcoef : Real.exp β - 1 ≤ (1 : ℝ) / 99 := by
    have hh := Real.exp_bound_div_one_sub_of_interval hβ hβ₁
    norm_num [β] at hh
    norm_num [β]
    linarith
  have hcap (x : Fin n → Bool) : (extensionDot x w) ^ 2 ≤ ((n ^ 2 : ℕ) : ℝ) := by
    have hcoord (j : Fin n) : |w j| ≤ 1 := by
      have hs : (w j)^2 ≤ squaredNorm w := by
        exact Finset.single_le_sum
          (f := fun j : Fin n => (w j)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_abs (w j), abs_nonneg (w j), hs.trans hw]
    have hz : |extensionDot x w| ≤ (n : ℝ) := by
      unfold extensionDot
      calc
        _ ≤ ∑ j : Fin n, |(extensionSign (x j) : ℝ) * w j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
          exact Finset.sum_le_sum (by
            intro j hj
            simpa only [abs_mul, abs_extensionSign_real, one_mul] using hcoord j)
        _ = _ := by simp
    push_cast
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have htail (j : ℕ) :
      uniformAverage S (fun x =>
        (if (j : ℝ) < (extensionDot x w)^2 then 1 else 0 : ℝ)) ≤
        6 * Real.exp (-(j : ℝ) / 8) := by
    have hr0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have he : ∀ x : Fin n → Bool,
        (j : ℝ) < (extensionDot x w)^2 ↔ √(j : ℝ) < |extensionDot x w| := by
      intro x
      have hh := sq_lt_sq₀ (Real.sqrt_nonneg (j : ℝ)) (abs_nonneg (extensionDot x w))
      rwa [Real.sq_sqrt hr0, sq_abs] at hh
    have ht := extensionTail_of_mgf S hS hmgf w hw (√(j : ℝ)) (Real.sqrt_nonneg _)
    simpa only [Real.sq_sqrt hr0, ← he] using ht
  calc
    _ ≤ uniformAverage S (fun x => 1 + (Real.exp β - 1) *
        ∑ j ∈ Finset.range (n^2),
          (if (j : ℝ) < (extensionDot x w)^2 then Real.exp (β * (j : ℝ)) else 0)) := by
        exact uniformAverage_mono S (fun x _ => exp_le_step_envelope β hβ (n^2) (hcap x))
    _ ≤ 1 + (Real.exp β - 1) *
        ∑ j ∈ Finset.range (n^2), Real.exp (β * (j : ℝ)) *
          (6 * Real.exp (-(j : ℝ) / 8)) := by
        rw [uniformAverage_add, uniformAverage_smul, uniformAverage_const S hS 1,
          uniformAverage_sum]
        gcongr with j hj
        have hfun : (fun x : Fin n → Bool =>
            if (j : ℝ) < (extensionDot x w)^2 then Real.exp (β * (j : ℝ)) else 0) =
            (fun x => Real.exp (β * (j : ℝ)) *
              (if (j : ℝ) < (extensionDot x w)^2 then 1 else 0)) := by
          funext x
          split <;> simp_all
        rw [hfun, uniformAverage_smul]
        exact mul_le_mul_of_nonneg_left (htail j) (Real.exp_pos _).le
    _ = 1 + (Real.exp β - 1) * (6 * ∑ j ∈ Finset.range (n^2),
          Real.exp ((β - 1 / 8) * (j : ℝ))) := by
        have hs :
            (∑ j ∈ Finset.range (n^2), Real.exp (β * (j : ℝ)) *
                (6 * Real.exp (-(j : ℝ) / 8))) =
              6 * ∑ j ∈ Finset.range (n^2), Real.exp ((β - 1 / 8) * (j : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
        rw [hs]
    _ ≤ 1 + (1 / 99 : ℝ) * (6 * (223 / 23)) := by
        have hgeo := exp_geom_bound (n^2)
        have hs0 : 0 ≤ ∑ j ∈ Finset.range (n^2), Real.exp ((β - 1 / 8) * (j : ℝ)) :=
          Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
        have hh := mul_le_mul hcoef (mul_le_mul_of_nonneg_left hgeo (by norm_num : (0 : ℝ) ≤ 6))
          (mul_nonneg (by norm_num) hs0) (by norm_num : (0 : ℝ) ≤ 1 / 99)
        linarith
    _ ≤ _ := by norm_num

end HadamardCount.PartialHadamard
