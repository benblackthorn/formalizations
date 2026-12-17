module

public import ApproximateDuality

/-! # The rank of integer lifts of binary parity

The sharp rank bound from parity alone (end of Section 7). An integer matrix `M` on the binary
`n`-cube lifts the inner product when `M x y ≡ x · y (mod 2)` for all `x, y`. The least
rational rank of such a lift is exactly `n`. On the unit vectors a lift reduces to the identity
modulo two, so this minor has odd determinant and rank `n`. The ordinary integer dot product of
the `0/1` representatives is a lift and factors through `ℤⁿ`, so it has rank at most `n`.
-/

public section
noncomputable section

namespace ApproximateDuality

/-- Unit vectors of the binary cube are orthonormal for the dot product modulo two. -/
theorem dot_single_single {n : ℕ} (i j : Fin n) :
    dot (Pi.single i (1 : ZMod 2)) (Pi.single j 1) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  unfold dot
  rw [Matrix.one_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact if_congr eq_comm rfl rfl

/-- **Lower bound.** An integer lift of the binary inner product on the `n`-cube has rational
rank at least `n`: its minor on the unit vectors is the identity modulo two, so it has odd
determinant. -/
theorem le_rank_of_lift {n : ℕ} (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ)
    (hM : ∀ x y, (M x y : ZMod 2) = dot x y) : n ≤ (M.map (fun a => (a : ℚ))).rank := by
  let u : Fin n → Fin n → ZMod 2 := fun i => Pi.single i 1
  have hN2 : (M.submatrix u u).map (fun a => (a : ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.submatrix_apply, hM]
    exact dot_single_single i j
  have hdet2 : (((M.submatrix u u).det : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_det, hN2, Matrix.det_one]
  have hdet : (M.submatrix u u).det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet2
    exact absurd hdet2 (by decide)
  have hunit : IsUnit ((M.submatrix u u).map (fun a => (a : ℚ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast hdet
  calc n = ((M.submatrix u u).map (fun a => (a : ℚ))).rank := by
        rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
    _ = ((M.map (fun a => (a : ℚ))).submatrix u u).rank := by rw [Matrix.submatrix_map]
    _ ≤ (M.map (fun a => (a : ℚ))).rank := Matrix.rank_submatrix_le _ _ _

/-- **Upper bound and existence.** The ordinary integer dot product of the `0/1`
representatives lifts the binary inner product and has rational rank exactly `n`. -/
theorem exists_lift_rank_eq (n : ℕ) :
    ∃ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
      (∀ x y, (M x y : ZMod 2) = dot x y) ∧ (M.map (fun a => (a : ℚ))).rank = n := by
  let X : Matrix (Fin n → ZMod 2) (Fin n) ℤ := Matrix.of fun x i => ((x i).val : ℤ)
  have hpar : ∀ x y, ((X * X.transpose) x y : ZMod 2) = dot x y := by
    intro x y
    simp [X, Matrix.mul_apply, dot]
  have hmap : (X * X.transpose).map (fun a => (a : ℚ)) =
      X.map (fun a => (a : ℚ)) * (X.map (fun a => (a : ℚ))).transpose := by
    ext x y
    simp [Matrix.mul_apply]
  refine ⟨X * X.transpose, hpar, le_antisymm ?_ (le_rank_of_lift _ hpar)⟩
  calc ((X * X.transpose).map (fun a => (a : ℚ))).rank
      ≤ (X.map (fun a => (a : ℚ))).rank := by
        rw [hmap]
        exact Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin n) := Matrix.rank_le_card_width _
    _ = n := Fintype.card_fin n

/-- **Parity rank.** Without an agreement assumption, the least rational rank of an integer
lift of the binary inner product on the `n`-cube is exactly `n`. -/
theorem parity_rank (n : ℕ) :
    IsLeast {r : ℕ | ∃ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
      (∀ x y, (M x y : ZMod 2) = dot x y) ∧ (M.map (fun a => (a : ℚ))).rank = r} n := by
  refine ⟨exists_lift_rank_eq n, ?_⟩
  rintro r ⟨M, hM, rfl⟩
  exact le_rank_of_lift M hM

end ApproximateDuality
