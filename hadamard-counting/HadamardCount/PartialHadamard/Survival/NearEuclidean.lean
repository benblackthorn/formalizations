/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Good
public import Mathlib.Analysis.Real.Sqrt

/-!
# Step 2 of the proof of Lemma 4.3: operator norms from the nets

The nets `𝒩_S` bound `A` on the vectors supported on `S`: if `‖Av‖ ≤ B` for every `v ∈ 𝒩_S`,
then `‖Aw‖ ≤ 2B` for every unit vector `w` supported on `S`. By Cauchy–Schwarz the phases
of the columns in `S` then satisfy `∑_{j∈S} (c_j · θ)² ≤ (2B)² ‖θ‖²`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The Euclidean norm `‖v‖`. -/
@[expose]
noncomputable def coordinateNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  Real.sqrt (squaredNorm v)

theorem coordinateNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ coordinateNorm v :=
  Real.sqrt_nonneg _

theorem sq_coordinateNorm {k : ℕ} (v : Fin k → ℝ) :
    (coordinateNorm v)^2 = squaredNorm v :=
  Real.sq_sqrt (squaredNorm_nonneg v)

theorem coordinateNorm_add {k : ℕ} (u v : Fin k → ℝ) :
    coordinateNorm (fun j => u j + v j) ≤ coordinateNorm u + coordinateNorm v := by
  apply (Real.sqrt_le_left (add_nonneg (coordinateNorm_nonneg u) (coordinateNorm_nonneg v))).2
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  change (∑ j, u j * v j) ≤ coordinateNorm u * coordinateNorm v at hh
  have he : squaredNorm (fun j => u j + v j) =
      squaredNorm u + squaredNorm v + 2 * ∑ j, u j * v j := by
    simp only [squaredNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he, ← sq_coordinateNorm u, ← sq_coordinateNorm v]
  linarith only [mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)]

theorem squaredNorm_smul_coord {k : ℕ} (v : Fin k → ℝ) (a : ℝ) :
    squaredNorm (fun j => a * v j) = a^2 * squaredNorm v := by
  simp [squaredNorm, mul_pow, Finset.mul_sum]

theorem coordinateNorm_smul_coord {k : ℕ} (v : Fin k → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    coordinateNorm (fun j => a * v j) = a * coordinateNorm v := by
  unfold coordinateNorm
  rw [squaredNorm_smul_coord, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem coordinateNorm_eq_zero {k : ℕ} (v : Fin k → ℝ) (h : coordinateNorm v = 0) :
    ∀ j, v j = 0 := by
  intro j
  have h0 : squaredNorm v = 0 := by rw [← sq_coordinateNorm, h, zero_pow (by norm_num)]
  have hs : (v j)^2 ≤ squaredNorm v :=
    Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  rw [h0] at hs
  nlinarith

theorem rowDot_add_coord {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (i : Fin k)
    (v w : Fin n → ℝ) : rowDot A i (fun j => v j + w j) = rowDot A i v + rowDot A i w := by
  simp [rowDot, mul_add, Finset.sum_add_distrib]

theorem rowDot_smul_coord {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (i : Fin k)
    (v : Fin n → ℝ) (a : ℝ) : rowDot A i (fun j => a * v j) = a * rowDot A i v := by
  unfold rowDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem rowDot_sq_bound {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsSignMatrix k n A) (i : Fin k) {S : Finset (Fin n)} (v : Fin n → ℝ)
    (hS : ∀ j ∉ S, v j = 0) : (rowDot A i v)^2 ≤ (S.card : ℝ) * squaredNorm v := by
  have hrow : rowDot A i v = ∑ j ∈ S, (A i j : ℝ) * v j := by
    unfold rowDot
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [hS j hj])
  have hsize : (∑ j ∈ S, (A i j : ℝ)^2) = (S.card : ℝ) := by
    calc
      (∑ j ∈ S, (A i j : ℝ)^2) = ∑ _ ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl (fun j _ => by rcases hA i j with h | h <;> norm_num [h])
      _ = (S.card : ℝ) := by simp
  rw [hrow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun j => (A i j : ℝ)) v).trans ?_
  rw [hsize]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => sq_nonneg (v j)))
    (Nat.cast_nonneg S.card)

theorem rowOperatorNorm_triangle {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v w : Fin n → ℝ) :
    coordinateNorm (fun i => rowDot A i (fun j => v j + w j)) ≤
      coordinateNorm (fun i => rowDot A i v) + coordinateNorm (fun i => rowDot A i w) := by
  simpa only [rowDot_add_coord] using
    coordinateNorm_add (fun i => rowDot A i v) (fun i => rowDot A i w)

theorem rowOperatorNorm_smul {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    coordinateNorm (fun i => rowDot A i (fun j => a * v j)) =
      a * coordinateNorm (fun i => rowDot A i v) := by
  simpa only [rowDot_smul_coord] using
    coordinateNorm_smul_coord (fun i => rowDot A i v) a ha

/-- If `1 ≤ |S| ≤ S_max` and `‖Av‖ ≤ B` for every `v` in the net `𝒩_S`, then `‖Aw‖ ≤ 2B` for every
unit vector `w` supported on `S`. The proof takes the supremum over these unit vectors. -/
theorem supported_operator_from_net {k n t : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsSignMatrix k n A) (nets : SupportedNets n t) {S : Finset (Fin n)}
    (hS : 1 ≤ S.card) (hcap : S.card ≤ maxSupportSize n t) (B : ℝ)
    (hB : ∀ v ∈ nets.points S, coordinateNorm (fun i => rowDot A i v) ≤ B)
    {w : Fin n → ℝ} (hw : supportedUnit S w) :
    coordinateNorm (fun i => rowDot A i w) ≤ 2 * B := by
  let imageNorm : Set ℝ := {r | ∃ w', supportedUnit S w' ∧
    r = coordinateNorm (fun i => rowDot A i w')}
  let U := sSup imageNorm
  have hne : imageNorm.Nonempty := ⟨_, w, hw, rfl⟩
  have hbd : BddAbove imageNorm := by
    refine ⟨Real.sqrt ((k : ℝ) * (S.card : ℝ)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    apply Real.sqrt_le_sqrt
    calc
      squaredNorm (fun i => rowDot A i v) ≤ ∑ _ : Fin k, (S.card : ℝ) := by
        unfold squaredNorm
        exact Finset.sum_le_sum (fun i _ => by
          simpa [hv.1] using rowDot_sq_bound hA i v hv.2)
      _ = (k : ℝ) * (S.card : ℝ) := by simp [nsmul_eq_mul]
  have hle (v : Fin n → ℝ) (hv : supportedUnit S v) :
      coordinateNorm (fun i => rowDot A i v) ≤ U := le_csSup hbd ⟨v, hv, rfl⟩
  have hU : 0 ≤ U := (coordinateNorm_nonneg _).trans (hle w hw)
  have hupper : U ≤ B + U/2 := by
    apply csSup_le hne
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hclose⟩ := nets.covering S hS hcap v hv
    let y : Fin n → ℝ := fun j => v j - z j
    let q := coordinateNorm y
    have hq0 : 0 ≤ q := coordinateNorm_nonneg y
    have hqhalf : q ≤ 1 / 2 := by
      apply (Real.sqrt_le_left (show (0 : ℝ) ≤ 1 / 2 by norm_num)).2
      norm_num
      exact hclose
    have hy (j : Fin n) (hj : j ∉ S) : y j = 0 := by
      simp [y, hv.2 j hj, (nets.unit S z hz).2 j hj]
    by_cases hq : q = 0
    · have he : v = z := by
        funext j
        exact sub_eq_zero.mp (coordinateNorm_eq_zero y hq j)
      rw [he]
      linarith [hB z hz]
    · let y' : Fin n → ℝ := fun j => q⁻¹ * y j
      have hy' : supportedUnit S y' := by
        constructor
        · change squaredNorm (fun j => q⁻¹ * y j) = _
          rw [squaredNorm_smul_coord, ← sq_coordinateNorm y]
          change (q⁻¹)^2 * q^2 = _
          field_simp
        · intro j hj
          simp [y', hy j hj]
      have he : v = fun j => z j + q * y' j := by
        funext j
        change v j = z j + q * (q⁻¹ * (v j - z j))
        rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
        ring
      have hsum : coordinateNorm (fun i => rowDot A i v) ≤
          coordinateNorm (fun i => rowDot A i z) +
            q * coordinateNorm (fun i => rowDot A i y') := by
        rw [he]
        exact (rowOperatorNorm_triangle A z (fun j => q * y' j)).trans_eq
          (congrArg (_ + ·) (rowOperatorNorm_smul A y' q hq0))
      have hn := (mul_le_mul_of_nonneg_left (hle y' hy') hq0).trans
        (mul_le_mul_of_nonneg_right hqhalf hU)
      linarith [hB z hz]
  exact (hle w hw).trans (by linarith)

/-- Under the same bound on the net, `∑_{j∈S} (c_j · θ)² ≤ (2B)² ‖θ‖²`, by Cauchy–Schwarz. -/
theorem restricted_column_normSq {k n t : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsSignMatrix k n A) (nets : SupportedNets n t) {S : Finset (Fin n)}
    (hcap : S.card ≤ maxSupportSize n t) (B : ℝ)
    (hB : 1 ≤ S.card → ∀ v ∈ nets.points S, coordinateNorm (fun i => rowDot A i v) ≤ B)
    (θ : Fin k → ℝ) :
    (∑ j ∈ S, (columnPhase A θ j)^2) ≤ (2 * B)^2 * squaredNorm θ := by
  classical
  let a : Fin n → ℝ := fun j => if j ∈ S then columnPhase A θ j else 0
  have ha : squaredNorm a = ∑ j ∈ S, (columnPhase A θ j)^2 := by
    unfold squaredNorm
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (f := fun j => (a j)^2) (fun j _ hj => by simp [a, hj])]
    exact Finset.sum_congr rfl (fun j hj => by simp [a, hj])
  let q := coordinateNorm a
  have hq0 : 0 ≤ q := coordinateNorm_nonneg a
  rw [← ha, ← sq_coordinateNorm]
  change q^2 ≤ _
  by_cases hq : q = 0
  · simpa [hq] using mul_nonneg (sq_nonneg (2 * B)) (squaredNorm_nonneg θ)
  · let w : Fin n → ℝ := fun j => q⁻¹ * a j
    have hS : 1 ≤ S.card := by
      by_contra! hz
      have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hzero : squaredNorm a = 0 := by simp [ha, he]
      exact hq (by simp [q, coordinateNorm, hzero])
    have hw : supportedUnit S w := by
      constructor
      · change squaredNorm (fun j => q⁻¹ * a j) = _
        rw [squaredNorm_smul_coord, ← sq_coordinateNorm a]
        change (q⁻¹)^2 * q^2 = _
        field_simp
      · intro j hj
        simp [w, a, hj]
    have hdual : (∑ i, θ i * rowDot A i w) = q := by
      unfold rowDot
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        (∑ j, ∑ i, θ i * ((A i j : ℝ) * w j)) =
            ∑ j, w j * columnPhase A θ j := by
          apply Finset.sum_congr rfl
          intro j hj
          unfold columnPhase
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = q⁻¹ * squaredNorm a := by
          unfold squaredNorm
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by
            by_cases hj : j ∈ S
            · simp only [w, a, ite_eq_left hj]
              ring
            · simp [w, a, hj])
        _ = q := by rw [← sq_coordinateNorm a]; change q⁻¹ * q^2 = q; field_simp
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ θ (fun i => rowDot A i w)
    change (∑ i, θ i * rowDot A i w) ≤
      coordinateNorm θ * coordinateNorm (fun i => rowDot A i w) at hc
    rw [hdual] at hc
    have hs := hc.trans (mul_le_mul_of_nonneg_left
      (supported_operator_from_net hA nets hS hcap B (hB hS) hw)
      (coordinateNorm_nonneg θ))
    have h := pow_le_pow_left₀ hq0 hs 2
    simpa only [mul_pow, sq_coordinateNorm, mul_comm] using h

end HadamardCount.PartialHadamard
