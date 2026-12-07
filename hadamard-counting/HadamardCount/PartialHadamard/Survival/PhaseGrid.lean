/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Survival.VoronoiPhase
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Step 3 of the proof of Lemma 4.3: a finite grid on the region outside `B_{r_log,k}`

The region of Step 3 is the part of `𝓕_k` outside the ball of radius `r_{log,k}`, whose
square is `1200² k log n / n` (`OutsideLogRadius`). One point is chosen in each occupied box of
the grid of mesh `1/n²`;
these points cover the region within `1/n²` in each coordinate, and for `n ≥ 3` there are
at most `n^(4k)` of them. If two points differ by at most `d ≥ 0` in each coordinate,
their phase sums for a sign matrix differ by at most `n k d`. If both points lie
in the region, their squared norms differ by at most `4kd`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- `θ` lies in the Voronoi cell `𝓕_k` outside the open ball of squared radius
`1200² k log n / n`: the region of Step 3 of the proof of Lemma 4.3. -/
@[expose]
def OutsideLogRadius (n : ℕ) {k : ℕ} (θ : Fin k → ℝ) : Prop :=
  θ ∈ voronoiCell k ∧ logRadiusSq n k ≤ squaredNorm θ

theorem region_coordinate_bound {n k : ℕ} {θ : Fin k → ℝ} (hθ : OutsideLogRadius n θ)
    (i : Fin k) : |θ i| ≤ 2 :=
  (voronoiCell_coordinate_bound hθ.1 i).trans (by linarith [Real.pi_lt_four])

/-- The box of the grid of mesh `1/n²` that contains a point of the region, coordinate by
coordinate. -/
@[expose]
noncomputable def gridBoxLabel {n k : ℕ} (θ : {θ : Fin k → ℝ // OutsideLogRadius n θ}) :
    Fin k → Fin (4 * n^2 + 1) := fun i =>
  ⟨⌊(θ.val i + 2) * (n : ℝ)^2⌋₊, by
    have habs := abs_le.mp (region_coordinate_bound θ.property i)
    have h0 : 0 ≤ (θ.val i + 2) * (n : ℝ)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hu : (θ.val i + 2) * (n : ℝ)^2 ≤ (4 : ℝ) * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hcast :
        (⌊(θ.val i + 2) * (n : ℝ)^2⌋₊ : ℝ) ≤ ((4 * n^2 : ℕ) : ℝ) := by
      simpa using (Nat.floor_le h0).trans hu
    have hN : ⌊(θ.val i + 2) * (n : ℝ)^2⌋₊ ≤ 4 * n^2 := by exact_mod_cast hcast
    omega⟩

/-- The boxes of the grid that contain a point of the region. -/
@[expose]
noncomputable def gridOccupied (n k : ℕ) : Finset (Fin k → Fin (4 * n^2 + 1)) := by
  classical
  exact Finset.univ.filter
    (fun f => ∃ θ : {θ : Fin k → ℝ // OutsideLogRadius n θ}, gridBoxLabel θ = f)

theorem mem_gridOccupied {n k : ℕ} (f : Fin k → Fin (4 * n^2 + 1)) :
    f ∈ gridOccupied n k ↔ ∃ θ : {θ : Fin k → ℝ // OutsideLogRadius n θ},
      gridBoxLabel θ = f := by
  classical
  simp [gridOccupied]

/-- A point of the region chosen in an occupied box. -/
@[expose]
noncomputable def gridRepresentative {n k : ℕ} (f : ↑(gridOccupied n k)) :
    {θ : Fin k → ℝ // OutsideLogRadius n θ} :=
  Classical.choose ((mem_gridOccupied f.val).1 f.property)

theorem gridRepresentative_label {n k : ℕ} (f : ↑(gridOccupied n k)) :
    gridBoxLabel (gridRepresentative f) = f.val :=
  Classical.choose_spec ((mem_gridOccupied f.val).1 f.property)

/-- The chosen points, one in each occupied box. -/
@[expose]
noncomputable def gridCenters (n k : ℕ) : Finset (Fin k → ℝ) := by
  classical
  exact (gridOccupied n k).attach.image (fun f => (gridRepresentative f).val)

theorem gridCenters_sub {n k : ℕ} {θ : Fin k → ℝ} (h : θ ∈ gridCenters n k) :
    OutsideLogRadius n θ := by
  classical
  obtain ⟨f, _, hθ⟩ := Finset.mem_image.mp h
  simpa [← hθ] using (gridRepresentative f).property

theorem gridBoxLabel_difference {n k : ℕ} (hn : 0 < n)
    (θ η : {θ : Fin k → ℝ // OutsideLogRadius n θ})
    (h : gridBoxLabel θ = gridBoxLabel η) (i : Fin k) :
    |θ.val i - η.val i| ≤ 1 / (n : ℝ)^2 := by
  let a := (θ.val i + 2) * (n : ℝ)^2
  let b := (η.val i + 2) * (n : ℝ)^2
  have ha : 0 ≤ a := mul_nonneg (by
    linarith [(abs_le.mp (region_coordinate_bound θ.property i)).1])
    (sq_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (by
    linarith [(abs_le.mp (region_coordinate_bound η.property i)).1])
    (sq_nonneg _)
  have he : ⌊a⌋₊ = ⌊b⌋₊ := congrArg (fun f : Fin k → Fin (4 * n^2 + 1) => (f i).val) h
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [he] at h1 h2
  have hd : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hns : 0 < (n : ℝ)^2 := by positivity
  apply (le_div_iff₀ hns).2
  have hh : a - b = (θ.val i - η.val i) * (n : ℝ)^2 := by dsimp [a, b]; ring
  simpa only [hh, abs_mul, abs_of_pos hns] using hd

/-- For `n ≥ 1`, every point of the region lies within `1/n²` in each coordinate of a chosen
point. -/
theorem gridCenters_cover {n k : ℕ} (hn : 0 < n) {θ : Fin k → ℝ}
    (hθ : OutsideLogRadius n θ) :
    ∃ η ∈ gridCenters n k, ∀ i, |θ i - η i| ≤ 1 / (n : ℝ)^2 := by
  classical
  let q : {θ : Fin k → ℝ // OutsideLogRadius n θ} := ⟨θ, hθ⟩
  let f : ↑(gridOccupied n k) :=
    ⟨gridBoxLabel q, (mem_gridOccupied _).2 ⟨q, rfl⟩⟩
  refine ⟨(gridRepresentative f).val, Finset.mem_image.mpr ⟨f, by simp, rfl⟩, ?_⟩
  intro i
  apply gridBoxLabel_difference hn q (gridRepresentative f)
  exact (gridRepresentative_label f).symm

theorem gridCenters_card {n k : ℕ} (hn : 3 ≤ n) :
    (gridCenters n k).card ≤ n^(4*k) := by
  classical
  calc
    (gridCenters n k).card ≤ (gridOccupied n k).attach.card := Finset.card_image_le
    _ = (gridOccupied n k).card := Finset.card_attach
    _ ≤ Fintype.card (Fin k → Fin (4 * n^2 + 1)) := Finset.card_le_univ _
    _ = (4 * n^2 + 1)^k := by simp
    _ ≤ (n^4)^k := by
      apply Nat.pow_le_pow_left
      have hns : 5 ≤ n^2 := by nlinarith
      calc
        4*n^2+1 ≤ 5*n^2 := by nlinarith
        _ ≤ n^2 * n^2 := Nat.mul_le_mul_right _ hns
        _ = n^4 := by ring
    _ = n^(4*k) := (pow_mul _ _ _).symm

theorem sin_sq_lipschitz (x y : ℝ) :
    |(Real.sin x)^2 - (Real.sin y)^2| ≤ |x - y| := by
  have h : (Real.sin x)^2 - (Real.sin y)^2 =
      Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    have hx := congrArg (fun z : ℝ => z * (Real.sin y)^2) (Real.sin_sq_add_cos_sq x)
    have hy := congrArg (fun z : ℝ => z * (Real.sin x)^2) (Real.sin_sq_add_cos_sq y)
    nlinarith
  rw [h, abs_mul]
  simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one (x + y))
    (Real.abs_sin_le_abs (x := x - y)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem phaseSum_difference_le {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsSignMatrix k n A) (θ η : Fin k → ℝ) (d : ℝ)
    (hd : ∀ i, |θ i - η i| ≤ d) :
    |phaseSum A θ - phaseSum A η| ≤ (n : ℝ) * ((k : ℝ) * d) := by
  unfold phaseSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ j : Fin n, |(Real.sin (columnPhase A θ j))^2 - (Real.sin (columnPhase A η j))^2|) ≤
        ∑ _ : Fin n, (k : ℝ) * d := by
      apply Finset.sum_le_sum
      intro j _
      apply (sin_sq_lipschitz _ _).trans
      unfold columnPhase
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        (∑ i : Fin k, |(A i j : ℝ) * θ i - (A i j : ℝ) * η i|) ≤
            ∑ _ : Fin k, d := by
          apply Finset.sum_le_sum
          intro i _
          rcases hA i j with h | h
          · simpa [h] using hd i
          · have he : (A i j : ℝ) * θ i - (A i j : ℝ) * η i = -(θ i - η i) := by
              rw [h]
              push_cast
              ring
            rw [he, abs_neg]
            exact hd i
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by simp [nsmul_eq_mul]

theorem squaredNorm_grid_difference {n k : ℕ} {θ η : Fin k → ℝ}
    (hθ : OutsideLogRadius n θ) (hη : OutsideLogRadius n η) (d : ℝ) (hd : 0 ≤ d)
    (hbox : ∀ i, |θ i - η i| ≤ d) :
    squaredNorm θ ≤ squaredNorm η + 4 * (k : ℝ) * d := by
  unfold squaredNorm
  have hpoint (i : Fin k) : (θ i)^2 - (η i)^2 ≤ 4*d := by
    have hθi := region_coordinate_bound hθ i
    have hηi := region_coordinate_bound hη i
    have hs : |θ i + η i| ≤ 4 :=
      (abs_add_le (θ i) (η i)).trans (by linarith)
    have hp : |θ i - η i| * |θ i + η i| ≤ d * 4 :=
      mul_le_mul (hbox i) hs (abs_nonneg _) hd
    calc
      (θ i)^2 - (η i)^2 = (θ i - η i) * (θ i + η i) := by ring
      _ ≤ |(θ i - η i) * (θ i + η i)| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := by simpa [mul_comm] using hp
  have hsum : ∑ i : Fin k, ((θ i)^2 - (η i)^2) ≤ ∑ _ : Fin k, 4*d :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith

end HadamardCount.PartialHadamard
