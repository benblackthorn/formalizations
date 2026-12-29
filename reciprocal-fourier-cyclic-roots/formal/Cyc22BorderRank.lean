module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Sum

public section

/- A nonzero pivot plus its borders suffice.  The factor and inverse
   cells are only modular checks; neither is assumed on the exact field. -/
namespace Cyc22.Eleven

variable {K : Type} [Field K] {n r : ℕ}

/-- Boolean equality check at one entry of a proposed matrix product. -/
@[expose] def productCell [DecidableEq K] (M : Matrix (Fin n) (Fin n) K)
    (U : Matrix (Fin n) (Fin r) K) (V : Matrix (Fin r) (Fin n) K)
    (i j : Fin n) : Bool := decide ((U * V) i j = M i j)

theorem factor_bound (U : Matrix (Fin n) (Fin r) K)
    (V : Matrix (Fin r) (Fin n) K) : (U * V).rank ≤ r := by
  have h := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  simpa only [Fintype.card_fin] using h

theorem checked_bound [DecidableEq K] (M : Matrix (Fin n) (Fin n) K)
    (U : Matrix (Fin n) (Fin r) K) (V : Matrix (Fin r) (Fin n) K)
    (ok : ∀ i j, productCell M U V i j = true) : M.rank ≤ r := by
  have e : U * V = M := Matrix.ext fun i j => of_decide_eq_true (ok i j)
  rw [← e]
  exact factor_bound U V

theorem checked_inverse [DecidableEq K] (P W : Matrix (Fin r) (Fin r) K)
    (ok : ∀ i j, productCell 1 W P i j = true) : P.det ≠ 0 := by
  have e : W * P = 1 := Matrix.ext fun i j => of_decide_eq_true (ok i j)
  intro bad
  have he := congrArg Matrix.det e
  rw [Matrix.det_mul, bad, mul_zero, Matrix.det_one] at he
  exact zero_ne_one he

/-- Extension of an index family by one extra label. -/
@[expose]
def append (ρ : Fin r → Fin n) (i : Fin n) : Fin r ⊕ Fin 1 → Fin n :=
  Sum.elim ρ (fun _ => i)

/-- Submatrix bordered by the chosen additional row and column. -/
@[expose]
def border (M : Matrix (Fin n) (Fin n) K) (ρ κ : Fin r → Fin n)
    (i j : Fin n) : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) K :=
  M.submatrix (append ρ i) (append κ j)

theorem zero_border (M : Matrix (Fin n) (Fin n) K) (ρ κ : Fin r → Fin n)
    (h : M.rank ≤ r) (i j : Fin n) : (border M ρ κ i j).det = 0 := by
  by_contra bad
  have hs : (border M ρ κ i j).rank ≤ M.rank :=
    Matrix.rank_submatrix_le M (append ρ i) (append κ j)
  have hr := hs.trans h
  rw [Matrix.rank_of_det_ne_zero bad, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hr
  omega

omit [Field K] in
private theorem as_blocks (M : Matrix (Fin n) (Fin n) K)
    (ρ κ : Fin r → Fin n) (i j : Fin n) :
    border M ρ κ i j = Matrix.fromBlocks
      (M.submatrix ρ κ) (M.submatrix ρ (fun _ : Fin 1 => j))
      (M.submatrix (fun _ : Fin 1 => i) κ)
      (M.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) := by
  apply Matrix.ext
  intro a b
  cases a <;> cases b <;> rfl

theorem rank_by_border (M : Matrix (Fin n) (Fin n) K) (ρ κ : Fin r → Fin n)
    (hp : (M.submatrix ρ κ).det ≠ 0)
    (hz : r < n → ∀ i j, (border M ρ κ i j).det = 0) : M.rank = r := by
  have low := Matrix.rank_submatrix_le M ρ κ
  rw [Matrix.rank_of_det_ne_zero hp, Fintype.card_fin] at low
  refine le_antisymm ?_ low
  by_cases h : r < n
  · let : Invertible (M.submatrix ρ κ) :=
      Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hp)
    have hM : M = (M.submatrix id κ * ⅟(M.submatrix ρ κ)) * M.submatrix ρ id := by
      apply Matrix.ext
      intro i j
      have e := hz h i j
      rw [as_blocks, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one, Matrix.sub_apply] at e
      have t := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hp)
      simp only [Matrix.mul_apply] at t ⊢
      exact t
    rw [hM]
    exact factor_bound _ _
  · have hw := Matrix.rank_le_card_width M
    rw [Fintype.card_fin] at hw
    omega

end Cyc22.Eleven
