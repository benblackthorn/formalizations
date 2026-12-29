module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

public section

/-! One actual normalized four-corner letter. If A is the powered
Hadamard input, its signs here are +il, -kl, +kj, -ij. The order of A
is n, not n². Closure and faithfulness are separate from these tests. -/

noncomputable section
open scoped ComplexConjugate
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι]

/-- Normalized four-entry Berezin matrix indexed by pairs of physical cells. -/
@[expose] def rectangle (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => (Fintype.card ι : ℂ)⁻¹ *
    (A p.1 q.2 * conj (A q.1 q.2) * A q.1 p.2 * conj (A p.1 p.2))

private theorem corners (n : ℕ) (a b c d e f g : ℂ) (hb : b * conj b = 1) :
    ((n : ℂ)⁻¹ * (a * conj b * c * conj d)) *
        conj ((n : ℂ)⁻¹ * (e * conj b * f * conj g)) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * (conj d * g)) * (c * conj f) * (a * conj e) := by
  calc
    _ = ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * (conj d * g)) * (c * conj f) * (a * conj e) *
        (b * conj b) := by
      simp only [map_mul, map_inv₀, Complex.conj_natCast, starRingEnd_self_apply]
      ring
    _ = _ := by rw [hb, mul_one]

variable [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}

theorem rectangle_unitary
    (flat : ∀ i j, A i j * conj (A i j) = 1)
    (rows : ∀ i r, (∑ l, A i l * conj (A r l)) = if i = r then (Fintype.card ι : ℂ) else 0)
    (cols : ∀ j s, (∑ k, A k j * conj (A k s)) = if j = s then (Fintype.card ι : ℂ) else 0) :
    rectangle A * (rectangle A).conjTranspose = 1 := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨r, s⟩
  let c := (Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹ * (conj (A i j) * A r s)
  let f := fun k => A k j * conj (A k s)
  let g := fun l => A i l * conj (A r l)
  calc
    _ = ∑ k, ∑ l, c * f k * g l := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.conjTranspose_apply, Complex.star_def]
      exact corners (Fintype.card ι) (A i l) (A k l) (A k j) (A i j)
        (A r l) (A k s) (A r s) (flat k l)
    _ = c * (∑ k, f k) * (∑ l, g l) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      dsimp only [c, f, g]
      rw [cols j s, rows i r]
      by_cases hi : i = r
      · subst r
        by_cases hj : j = s
        · subst s
          have nz : (Fintype.card ι : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
          have flip : conj (A i j) * A i j = 1 := (mul_comm _ _).trans (flat i j)
          simp only [flip, Matrix.one_apply_eq, ite_true]
          calc
            _ = ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)) *
                ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)) := by ring
            _ = _ := by rw [inv_mul_cancel₀ nz, one_mul]
        · simp [hj]
      · simp [hi]

/-- Every row gauge is fixed, so in particular b = 1 gives a common
nonzero vector independent of which letter is used. -/
theorem rectangle_fixes_rows
    (flat : ∀ i j, A i j * conj (A i j) = 1)
    (rows : ∀ i r, (∑ l, A i l * conj (A r l)) = if i = r then (Fintype.card ι : ℂ) else 0)
    (b : ι → ℂ) :
    (rectangle A).mulVec (fun p => b p.1) = (fun p => b p.1) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ k, ((Fintype.card ι : ℂ)⁻¹ * (A k j * conj (A i j)) * b k) *
        (∑ l, A i l * conj (A k l)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [rectangle, Matrix.of_apply]
      ring
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [rows i i, ite_eq_left rfl, flat i j]
        have nz : (Fintype.card ι : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
        calc
          _ = ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)) * b i := by ring
          _ = _ := by rw [inv_mul_cancel₀ nz, one_mul]
      · intro k _ hk
        rw [rows i k, ite_eq_right (Ne.symm hk), mul_zero]

end Butson.SheetMeasure
end
