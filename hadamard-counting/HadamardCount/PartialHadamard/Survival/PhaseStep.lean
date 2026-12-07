/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.PartialHadamard
import HadamardCount.PartialHadamard.Good
public import HadamardCount.PartialHadamard.Survival.StoppedProcess
import HadamardCount.PartialHadamard.Core
public import HadamardCount.PartialHadamard.Survival.PhaseScalars

/-!
# Step 3 of the proof of Lemma 4.3: one step of the moment recursion

The moment `f_k = E[e^(-α₀ Ψ_k)]` of the phase sum along a stopped process on rows, for a
fixed sequence of angles `θ`. Adding a row `x` changes `Ψ` by the identity of
`sin_sq_add_sign`, whose last term is linear in `x`, so the bound
`E[e^(x·v)] ≤ 3 e^(‖v‖²)` of Lemma 4.2(2) gives one step of the recursion for small
angles (`phaseMoment_small`) and for moderate angles (`phaseMoment_moderate`).
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The phase `c_j · θ` of column `j` of the matrix of `p`, at the first `k` angles of `θ`. -/
@[expose]
noncomputable def prefixAngle {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k)
    (j : Fin n) : ℝ :=
  columnPhase (matrixOfWords p) (fun i => θ i.val) j

/-- The phase sum `Ψ_k` of the matrix of `p`, at the first `k` angles of `θ`. -/
@[expose]
noncomputable def prefixPhaseSum {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k) : ℝ :=
  phaseSum (matrixOfWords p) (fun i => θ i.val)

/-- The vector `v_j = -(α₀/2) sin(2θ_k) sin(2 c_j · θ)` of the recursion.
After appending `x`, the phase sum is `cos(2θ_k) Ψ_k + n sin²(θ_k) - (x · v)/α₀`. -/
@[expose]
noncomputable def successorTilt {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k) :
    Fin n → ℝ :=
  fun j => -(alphaZero / 2) * Real.sin (2 * θ k) * Real.sin (2 * prefixAngle θ p j)

theorem prefixAngle_snoc {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k)
    (x : Row n) (j : Fin n) :
    prefixAngle θ (Fin.snoc p x) j = prefixAngle θ p j + (extensionSign (x j) : ℝ) * θ k := by
  unfold prefixAngle columnPhase
  rw [Fin.sum_univ_castSucc]
  simp

theorem prefixPhaseSum_snoc_tilt {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k)
    (x : Row n) :
    -alphaZero * prefixPhaseSum θ (Fin.snoc p x) =
      -alphaZero * (Real.cos (2 * θ k) * prefixPhaseSum θ p + (n : ℝ) * (Real.sin (θ k))^2)
        + extensionDot x (successorTilt θ p) := by
  have h (j : Fin n) := sin_sq_add_sign (prefixAngle θ p j) (θ k) (extensionSign (x j))
    (extensionSign_isSign (x j))
  change -alphaZero * (∑ j, (Real.sin (prefixAngle θ (Fin.snoc p x) j))^2) =
      -alphaZero * (Real.cos (2 * θ k) * (∑ j, (Real.sin (prefixAngle θ p j))^2) +
          (n : ℝ) * (Real.sin (θ k))^2) + extensionDot x (successorTilt θ p)
  simp_rw [prefixAngle_snoc, h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold extensionDot successorTilt
  rw [mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem successorTilt_abs_le {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k) (j : Fin n) :
    |successorTilt θ p j| ≤ 1 := by
  have hp : |Real.sin (2 * θ k)| ≤ 1 := Real.abs_sin_le_one _
  have hq : |Real.sin (2 * prefixAngle θ p j)| ≤ 1 := Real.abs_sin_le_one _
  have hprod : |Real.sin (2 * θ k)| * |Real.sin (2 * prefixAngle θ p j)| ≤ 1 := by
    simpa using mul_le_mul hp hq (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  unfold successorTilt alphaZero
  rw [abs_mul, abs_mul, show |-(1 / 100 / 2 : ℝ)| = 1 / 200 by norm_num, mul_assoc]
  linarith [mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 1 / 200 by norm_num)]

theorem successorTilt_norm_le_angle {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k) :
    squaredNorm (successorTilt θ p) ≤
      4 * alphaZero^2 * (θ k)^2 * prefixPhaseSum θ p := by
  unfold squaredNorm
  change (∑ j, (successorTilt θ p j)^2) ≤
    4 * alphaZero^2 * (θ k)^2 * ∑ j, (Real.sin (prefixAngle θ p j))^2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have ha : (Real.sin (2 * θ k))^2 ≤ 4 * (θ k)^2 := by
    nlinarith [Real.sin_sq_le_sq (x := 2 * θ k)]
  have hb : (Real.sin (2 * prefixAngle θ p j))^2 ≤ 4 * (Real.sin (prefixAngle θ p j))^2 := by
    rw [Real.sin_two_mul]
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (prefixAngle θ p j))
      (sq_nonneg (Real.sin (prefixAngle θ p j)))]
  calc
    (successorTilt θ p j)^2 =
        (alphaZero^2 / 4) * ((Real.sin (2 * θ k))^2 *
          (Real.sin (2 * prefixAngle θ p j))^2) := by unfold successorTilt; ring
    _ ≤ (alphaZero^2 / 4) * ((4 * (θ k)^2) * (4 * (Real.sin (prefixAngle θ p j))^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem successorTilt_norm_le_sin {k n : ℕ} (θ : ℕ → ℝ) (p : Path (Row n) k) :
    squaredNorm (successorTilt θ p) ≤ alphaZero^2 / 4 * (Real.sin (2 * θ k))^2 * (n : ℝ) := by
  unfold squaredNorm
  calc
    (∑ j : Fin n, (successorTilt θ p j)^2) ≤
        ∑ _ : Fin n, alphaZero^2 / 4 * (Real.sin (2 * θ k))^2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (2 * prefixAngle θ p j))
        (by positivity : 0 ≤ alphaZero^2 / 4 * (Real.sin (2 * θ k))^2)
      unfold successorTilt
      nlinarith
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- One step of the recursion at a fixed sequence `p`: if `E[e^(x·v)] ≤ 3 e^(‖v‖²)` for the next
row `x` whenever `‖v‖_∞ ≤ 1`, then the expectation of `e^(-α₀ Ψ)` after the step is at most
`3 exp(-α₀ (cos(2θ_k) Ψ_k + n sin²θ_k) + ‖v‖²)`, where `v` is `successorTilt θ p`. -/
theorem tilted_conditional_bound {k n : ℕ} (K : StoppedProcess (Row n)) (hK : K.Valid)
    (θ : ℕ → ℝ) (p : Path (Row n) k)
    (hm : K.alive k p → ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      (∑ x, K.jump k p x * Real.exp (extensionDot x v)) ≤ 3 * Real.exp (squaredNorm v)) :
    (∑ x, K.jump k p x * Real.exp (-alphaZero * prefixPhaseSum θ (Fin.snoc p x))) ≤
      3 * Real.exp (-alphaZero *
        (Real.cos (2 * θ k) * prefixPhaseSum θ p + (n : ℝ) * (Real.sin (θ k))^2) +
          squaredNorm (successorTilt θ p)) := by
  by_cases h : K.alive k p
  · let d := -alphaZero *
      (Real.cos (2 * θ k) * prefixPhaseSum θ p + (n : ℝ) * (Real.sin (θ k))^2)
    let v := successorTilt θ p
    have hsum := hm h v (successorTilt_abs_le θ p)
    calc
      (∑ x, K.jump k p x * Real.exp (-alphaZero * prefixPhaseSum θ (Fin.snoc p x))) =
          Real.exp d * ∑ x, K.jump k p x * Real.exp (extensionDot x v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [prefixPhaseSum_snoc_tilt, Real.exp_add]
        change K.jump k p x * (Real.exp d * Real.exp (extensionDot x v)) =
          Real.exp d * (K.jump k p x * Real.exp (extensionDot x v))
        ring
      _ ≤ Real.exp d * (3 * Real.exp (squaredNorm v)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  · simp [jump_eq_zero_of_dead K hK h]
    positivity

/-- The mass that reaches height `k` is at most `1`. -/
theorem incoming_le_one {α : Type*} [Fintype α] (K : StoppedProcess α) (hK : K.Valid) (k : ℕ) :
    incoming K k ≤ 1 := by
  induction k with
  | zero => simp [incoming_zero]
  | succ k ih =>
    rw [incoming_succ K hK]
    apply le_trans _ ih
    unfold surviving incoming expectation
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
      restrict_le_self (P := K.alive k p) (mass_nonneg K hK k p))

/-- The moment `f_k = E[e^(-α₀ Ψ_k)]` of the phase sum at height `k`. -/
@[expose]
noncomputable def phaseMoment {n : ℕ} (K : StoppedProcess (Row n)) (θ : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  expectation K k (fun p => Real.exp (-alphaZero * prefixPhaseSum θ p))

/-- One step for a small angle `|θ_k| ≤ 1/8`:
`f_{k+1} ≤ 3 e^(-n θ_k² / 250) f_k + 3 e^(-3n / 1250)`. -/
theorem phaseMoment_small {k n : ℕ} (K : StoppedProcess (Row n)) (hK : K.Valid) (θ : ℕ → ℝ)
    (ha : |θ k| ≤ 1 / 8)
    (hm : ∀ p : Path (Row n) k, K.alive k p → ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      (∑ x, K.jump k p x * Real.exp (extensionDot x v)) ≤ 3 * Real.exp (squaredNorm v)) :
    phaseMoment K θ (k + 1) ≤
      3 * Real.exp (-(1 / 250 : ℝ) * (n : ℝ) * (θ k)^2) * phaseMoment K θ k +
      3 * Real.exp (-(3 / 1250 : ℝ) * (n : ℝ)) := by
  have hp (p : Path (Row n) k) :
      (∑ x, K.jump k p x * Real.exp (-alphaZero * prefixPhaseSum θ (Fin.snoc p x))) ≤
        3 * Real.exp (-(1 / 250 : ℝ) * (n : ℝ) * (θ k)^2) *
          Real.exp (-alphaZero * prefixPhaseSum θ p) + 3 * Real.exp (-(3 / 1250 : ℝ) * n) := by
    apply le_trans (tilted_conditional_bound K hK θ p (hm p))
    by_cases hz : prefixPhaseSum θ p ≤ (n : ℝ) / 4
    · have hs := small_angle_low_bound (Nat.cast_nonneg n) hz ha
        (successorTilt_norm_le_angle θ p)
      have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by norm_num : (0 : ℝ) ≤ 3)
      have heq : Real.exp (-alphaZero * prefixPhaseSum θ p - (1/250 : ℝ) * (n : ℝ) * (θ k)^2) =
          Real.exp (-(1/250 : ℝ) * (n : ℝ) * (θ k)^2) * Real.exp
            (-alphaZero * prefixPhaseSum θ p) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq] at he
      nlinarith only [he, Real.exp_nonneg (-(3 / 1250 : ℝ) * (n : ℝ))]
    · have hh1 : (Real.sin (2 * θ k))^2 ≤ (1 / 4 : ℝ) := by
        have hl := neg_le_abs (θ k)
        have hr := le_abs_self (θ k)
        have hs : (0 : ℝ) ≤ (1 / 8 : ℝ) + θ k := by linarith
        have ht : (0 : ℝ) ≤ (1 / 8 : ℝ) - θ k := by linarith
        nlinarith [Real.sin_sq_le_sq (x := 2 * θ k), mul_nonneg hs ht]
      have hh : squaredNorm (successorTilt θ p) ≤ alphaZero^2 / 16 * (n : ℝ) := by
        calc
          _ ≤ alphaZero^2 / 4 * (Real.sin (2 * θ k))^2 * (n : ℝ) :=
            successorTilt_norm_le_sin θ p
          _ ≤ alphaZero^2 / 4 * (1/4 : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh1 (by positivity)) (Nat.cast_nonneg n)
          _ = _ := by ring
      have hs := small_angle_high_bound (Nat.cast_nonneg n) (le_of_not_ge hz) ha hh
      have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by norm_num : (0 : ℝ) ≤ 3)
      have hpos : 0 ≤ 3 * Real.exp (-(1 / 250 : ℝ) * (n : ℝ) * (θ k)^2) *
          Real.exp (-alphaZero * prefixPhaseSum θ p) := by positivity
      linarith
  rw [phaseMoment, expectation_succ]
  calc
    (∑ p, mass K k p * ∑ x, K.jump k p x *
            Real.exp (-alphaZero * prefixPhaseSum θ (Fin.snoc p x))) ≤
        ∑ p, mass K k p * (3 * Real.exp (-(1 / 250 : ℝ) * (n : ℝ) * (θ k)^2) *
          Real.exp (-alphaZero * prefixPhaseSum θ p) + 3 * Real.exp (-(3 / 1250 : ℝ) * n)) :=
      Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hp p) (mass_nonneg K hK k p))
    _ = 3 * Real.exp (-(1 / 250 : ℝ) * (n : ℝ) * (θ k)^2) * phaseMoment K θ k +
          (3 * Real.exp (-(3 / 1250 : ℝ) * n)) * incoming K k := by
      unfold phaseMoment incoming expectation
      simp only [mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring
    _ ≤ _ := by
      have hm' := mul_le_mul_of_nonneg_left (incoming_le_one K hK k)
        (by positivity : 0 ≤ 3 * Real.exp (-(3 / 1250 : ℝ) * n))
      linarith

/-- One step for a moderate angle `1/8 ≤ |θ_k| ≤ π/2 - 1/8`: `f_{k+1} ≤ 3 e^(-13n / 100000)`. -/
theorem phaseMoment_moderate {k n : ℕ} (K : StoppedProcess (Row n)) (hK : K.Valid) (θ : ℕ → ℝ)
    (ha : (1 / 8 : ℝ) ≤ |θ k|) (hb : |θ k| ≤ Real.pi / 2 - 1 / 8)
    (hm : ∀ p : Path (Row n) k, K.alive k p → ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      (∑ x, K.jump k p x * Real.exp (extensionDot x v)) ≤ 3 * Real.exp (squaredNorm v)) :
    phaseMoment K θ (k + 1) ≤ 3 * Real.exp (-(13 / 100000 : ℝ) * (n : ℝ)) := by
  have hp (p : Path (Row n) k) :
      (∑ x, K.jump k p x * Real.exp (-alphaZero * prefixPhaseSum θ (Fin.snoc p x))) ≤
        3 * Real.exp (-(13 / 100000 : ℝ) * (n : ℝ)) := by
    apply le_trans (tilted_conditional_bound K hK θ p (hm p))
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
    apply Real.exp_le_exp.mpr
    apply moderate_angle_bound (phaseSum_nonneg _ _) (phaseSum_le _ _) ha hb
    refine (successorTilt_norm_le_sin θ p).trans ?_
    calc
      alphaZero^2 / 4 * (Real.sin (2 * θ k))^2 * (n : ℝ) ≤ alphaZero^2 / 4 * 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _)
          (by positivity)) (Nat.cast_nonneg n)
      _ = _ := by ring
  rw [phaseMoment, expectation_succ]
  calc
    (∑ p, mass K k p * ∑ x, K.jump k p x *
            Real.exp (-alphaZero * prefixPhaseSum θ (Fin.snoc p x))) ≤
        ∑ p, mass K k p * (3 * Real.exp (-(13 / 100000 : ℝ) * (n : ℝ))) :=
      Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hp p) (mass_nonneg K hK k p))
    _ = (3 * Real.exp (-(13 / 100000 : ℝ) * (n : ℝ))) * incoming K k := by
      unfold incoming expectation
      simp only [one_mul, Finset.mul_sum, mul_comm]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left (incoming_le_one K hK k)
        (by positivity : 0 ≤ 3 * Real.exp (-(13 / 100000 : ℝ) * (n : ℝ)))

end HadamardCount.PartialHadamard
