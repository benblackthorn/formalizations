/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Good
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Voronoi cell `𝓕_k` and the phase sum

Bounds on the points of the Voronoi cell `𝓕_k` of the period lattice
`(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`: `|θ_a| ≤ π/2` and `|θ_a| + |θ_b| ≤ π/2` for `a ≠ b`. For a
sign matrix, translation by a point of this lattice does not change the phase sum, and
every `θ ∈ 𝓕_k` has a recentred angle `θ'` with the same phase sums whose coordinates after
the first lie in `[-(π/2 - 1/8), π/2 - 1/8]` (`voronoi_recenter`).
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

theorem voronoi_inner {k : ℕ} {θ : Fin k → ℝ} (hθ : θ ∈ voronoiCell k)
    (m : Fin k → ℤ) (hm : Even (∑ i, m i)) :
    (∑ i, θ i * (m i : ℝ)) ≤ (Real.pi / 4) * ∑ i, (m i : ℝ)^2 := by
  have h := hθ m hm
  unfold squaredNorm at h
  have hf (i : Fin k) :
      (θ i - (Real.pi / 2) * (m i : ℝ))^2 =
        (θ i)^2 - Real.pi * (θ i * (m i : ℝ)) +
          (Real.pi^2 / 4) * ((m i : ℝ)^2) := by ring
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  by_contra! hh
  have hs := mul_lt_mul_of_pos_left hh Real.pi_pos
  linarith [show Real.pi * ((Real.pi / 4) * ∑ i, (m i : ℝ)^2) =
    (Real.pi^2 / 4) * ∑ i, (m i : ℝ)^2 by ring]

/-- Every point of `𝓕_k` has `|θ_a| ≤ π/2`. -/
theorem voronoiCell_coordinate_bound {k : ℕ} {θ : Fin k → ℝ} (hθ : θ ∈ voronoiCell k)
    (i : Fin k) : |θ i| ≤ Real.pi / 2 := by
  classical
  let p : Fin k → ℤ := Pi.single i (2 : ℤ)
  let q : Fin k → ℤ := Pi.single i (-2 : ℤ)
  have hp : Even (∑ j, p j) := by simp [p, Pi.single_apply]
  have hq : Even (∑ j, q j) := by simp [q, Pi.single_apply]
  have h1 := voronoi_inner hθ p hp
  have h2 := voronoi_inner hθ q hq
  simp [p, Pi.single_apply, apply_ite, ite_pow, Finset.sum_ite_eq'] at h1
  simp [q, Pi.single_apply, apply_ite, ite_pow, Finset.sum_ite_eq'] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem voronoi_two_coordinates {k : ℕ} {θ : Fin k → ℝ} (hθ : θ ∈ voronoiCell k)
    {i j : Fin k} (hij : i ≠ j) : |θ i| + |θ j| ≤ Real.pi / 2 := by
  classical
  let u : ℤ := if 0 ≤ θ i then 1 else -1
  let v : ℤ := if 0 ≤ θ j then 1 else -1
  let p : Fin k → ℤ := Pi.single i u + Pi.single j v
  have hu : u = 1 ∨ u = -1 := by by_cases h : 0 ≤ θ i <;> simp [u, h]
  have hv : v = 1 ∨ v = -1 := by by_cases h : 0 ≤ θ j <;> simp [v, h]
  have he : Even (∑ l, p l) := by
    simp [p, Pi.single_apply, Finset.sum_add_distrib]
    rcases hu with h | h <;> rcases hv with h' | h' <;> rw [h, h'] <;> decide
  have ha : (∑ l, θ l * (p l : ℝ)) = θ i * u + θ j * v := by
    have hterm (l : Fin k) : θ l * (p l : ℝ) =
        (if l = i then θ l * (u : ℝ) else 0) + (if l = j then θ l * (v : ℝ) else 0) := by
      simp only [p, Pi.add_apply, Int.cast_add, Pi.single_apply, Int.cast_ite, Int.cast_zero,
        mul_add, mul_ite, mul_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hprod (l : Fin k) : (p l : ℝ)^2 = (if l = i then (u : ℝ)^2 else 0) +
      (if l = j then (v : ℝ)^2 else 0) := by
    by_cases hi : l = i <;> by_cases hj : l = j
    · exfalso
      exact hij (hi.symm.trans hj)
    · subst l
      simp [p, hij]
    · subst l
      simp [p, Ne.symm hij]
    · simp [p, hi, hj]
  have hb : (∑ l, (p l : ℝ)^2) = 2 := by
    simp_rw [hprod, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rcases hu with h | h <;> rcases hv with h' | h' <;> norm_num [h, h']
  have hui : θ i * (u : ℝ) = |θ i| := by
    by_cases h : 0 ≤ θ i
    · simp [u, h, abs_of_nonneg h]
    · have hle : θ i ≤ 0 := by linarith
      simp [u, h, abs_of_nonpos hle]
  have hvj : θ j * (v : ℝ) = |θ j| := by
    by_cases h : 0 ≤ θ j
    · simp [v, h, abs_of_nonneg h]
    · have hle : θ j ≤ 0 := by linarith
      simp [v, h, abs_of_nonpos hle]
  have h := voronoi_inner hθ p he
  rw [ha, hb, hui, hvj] at h
  linarith

private theorem column_dot_even {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsSignMatrix k n A) (j : Fin n) (m : Fin k → ℤ)
    (hm : Even (∑ i, m i)) : Even (∑ i, A i j * m i) := by
  obtain ⟨p, hp⟩ := hm
  let v : Fin k → ℤ := fun i => if A i j = 1 then 0 else -m i
  refine ⟨p + ∑ i, v i, ?_⟩
  have h (i : Fin k) : A i j * m i = m i + 2 * v i := by
    rcases hA i j with h | h
    · simp [v, h]
    · have hv : v i = -m i := by simp [v, h]
      rw [h, hv]
      ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
  ring

/-- For a sign matrix, translating `θ` by `(π/2) m`, with `m ∈ ℤ^k` of even coordinate sum, does
not change the phase sum. -/
theorem phaseSum_translate {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (hA : IsSignMatrix k n A) (θ : Fin k → ℝ) (m : Fin k → ℤ)
    (hm : Even (∑ i, m i)) :
    phaseSum A (fun i => θ i - (Real.pi / 2) * (m i : ℝ)) = phaseSum A θ := by
  unfold phaseSum
  refine Finset.sum_congr rfl (fun j _ => ?_)
  obtain ⟨q, hq⟩ := column_dot_even hA j m hm
  have hd : columnPhase A (fun i => θ i - (Real.pi / 2) * (m i : ℝ)) j =
      columnPhase A θ j - (q : ℝ) * Real.pi := by
    unfold columnPhase
    have hf (i : Fin k) : (A i j : ℝ) * (θ i - (Real.pi / 2) * (m i : ℝ)) =
        (A i j : ℝ) * θ i - (Real.pi / 2) * ((A i j : ℝ) * (m i : ℝ)) := by ring
    simp_rw [hf, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hq
    push_cast at hcast
    rw [hcast]
    ring
  rw [hd, Real.sin_sub, Real.sin_int_mul_pi, mul_zero, sub_zero]
  have hsq := Real.sin_sq_add_cos_sq ((q : ℝ) * Real.pi)
  rw [Real.sin_int_mul_pi, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hsq
  rw [mul_pow, hsq, mul_one]

/-- The recentring of Step 3 of the proof of Lemma 4.3: for `θ ∈ 𝓕_k` there is `θ'` with the same
phase sum for every sign matrix, `|θ'_1| ≤ π/2 + 1/8`, `|θ'_a| ≤ π/2 - 1/8` for every later
coordinate, and `θ' = θ` if every `|θ'_a| ≤ 1/8`. -/
theorem voronoi_recenter {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) (hθ : θ ∈ voronoiCell k) :
    ∃ θ' : Fin k → ℝ,
      (∀ (n : ℕ) (A : Matrix (Fin k) (Fin n) ℤ), IsSignMatrix k n A →
        phaseSum A θ' = phaseSum A θ) ∧
      |θ' ⟨0, hk⟩| ≤ Real.pi / 2 + 1 / 8 ∧
      (∀ j : Fin k, j.val ≠ 0 → |θ' j| ≤ Real.pi / 2 - 1 / 8) ∧
      ((∀ j : Fin k, |θ' j| ≤ 1 / 8) → θ' = θ) := by
  classical
  let i : Fin k := ⟨0, hk⟩
  by_cases hbig : ∃ j : Fin k, j.val ≠ 0 ∧ Real.pi / 2 - 1 / 8 < |θ j|
  · obtain ⟨j, hj, hjlarge⟩ := hbig
    have hij : i ≠ j := by
      intro h
      exact hj (congrArg Fin.val h.symm)
    let sg : ℤ := if 0 ≤ θ j then 1 else -1
    let m : Fin k → ℤ := Pi.single i (1 : ℤ) + Pi.single j sg
    let θ' : Fin k → ℝ := fun l => θ l - (Real.pi / 2) * (m l : ℝ)
    have hsg : sg = 1 ∨ sg = -1 := by by_cases h : 0 ≤ θ j <;> simp [sg, h]
    have hm : Even (∑ l, m l) := by
      simp [m, Pi.single_apply, Finset.sum_add_distrib]
      rcases hsg with h | h <;> rw [h] <;> decide
    have hi : |θ i| ≤ 1 / 8 := by
      linarith [voronoi_two_coordinates hθ hij]
    have hmi : m i = 1 := by simp [m, hij]
    have hmj : m j = sg := by simp [m, Ne.symm hij]
    have hi' : |θ' i| ≤ Real.pi / 2 + 1 / 8 := by
      simp only [θ', hmi, Int.cast_one, mul_one]
      exact (abs_sub _ _).trans (by rw [abs_of_pos Real.pi_div_two_pos]; linarith)
    have hilarge : (1 / 8 : ℝ) < |θ' i| := by
      have hθi := le_abs_self (θ i)
      have hpos : θ i - Real.pi / 2 ≤ 0 := by linarith [Real.pi_gt_three]
      simp [θ', hmi, abs_of_nonpos hpos]
      linarith [Real.pi_gt_three]
    have hj' : |θ' j| ≤ 1 / 8 := by
      have hjbound := voronoiCell_coordinate_bound hθ j
      by_cases h : 0 ≤ θ j
      · rw [abs_of_nonneg h] at hjbound hjlarge
        have hv : θ j - Real.pi / 2 ≤ 0 := by linarith
        have he : θ' j = θ j - Real.pi / 2 := by simp [θ', hmj, sg, h]
        rw [he, abs_of_nonpos hv]
        linarith
      · have hle : θ j ≤ 0 := by linarith
        rw [abs_of_nonpos hle] at hjbound hjlarge
        have hv : 0 ≤ θ j + Real.pi / 2 := by linarith
        have he : θ' j = θ j + Real.pi / 2 := by simp [θ', hmj, sg, h]
        rw [he, abs_of_nonneg hv]
        linarith
    refine ⟨θ', fun n A hA => phaseSum_translate A hA θ m hm, hi', ?_, ?_⟩
    · intro l hl
      have h0 : l ≠ i := by
        intro h
        exact hl (congrArg Fin.val h)
      by_cases h : l = j
      · subst l
        linarith [Real.pi_gt_three]
      · have hl' : |θ l| ≤ 1 / 8 := by linarith [voronoi_two_coordinates hθ h]
        have he : m l = 0 := by simp [m, h0, h]
        simp [θ', he]
        linarith [Real.pi_gt_three]
    · intro hall
      exact (not_lt_of_ge (hall i) hilarge).elim
  · refine ⟨θ, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl⟩
    · linarith [voronoiCell_coordinate_bound hθ i]
    · intro j hj
      exact le_of_not_gt (fun h => hbig ⟨j, hj, h⟩)

end HadamardCount.PartialHadamard
