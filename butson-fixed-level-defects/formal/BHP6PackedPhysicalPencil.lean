module

public import BHP6MarkedPolynomialUniqueness
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace BHP6.SignedBase

open Complex Matrix Polynomial
open scoped ComplexConjugate Polynomial
open BHP6.Dita BHP6.Dita.RawChart BHP6.MarkedTraceInput

/-- The real/imaginary split of the literal dephased velocity coefficients.
Rows use the printed lexicographic pair order and columns use row-major
original non-anchor coordinates. There is no tangent-basis change. -/
@[expose] noncomputable def physical (u v : ℝ) : Matrix (Fin 30) (Fin 25) ℝ :=
  Matrix.of fun r s =>
    let (p,d) := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).symm r
    let (h,j) := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).symm s
    let e := pair p
    let c : ℂ := ⟨u,v⟩
    let w := board c (site e.1) (site j.succ) * conj (board c (site e.2) (site j.succ))
    let z := if h.succ = e.1 then w else if h.succ = e.2 then -w else 0
    if d = 0 then z.re else z.im

theorem physical_entry (u v : ℝ) (huv : u*u + v*v = 1)
    (p : Fin 15) (d : Fin 2) (h j : Fin 5) :
    physical u v (finProdFinEquiv (p,d)) (finProdFinEquiv (h,j)) =
      scalar (rawTriple p d h j) u v := by
  have read := original_coefficient p h j u v huv
  dsimp only at read
  simp only [physical, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [read]
  fin_cases d <;> rfl

/-- Physical pencil at the rational parametrization of the unit circle. -/
@[expose] noncomputable def physicalAt (t : ℝ) : Matrix (Fin 30) (Fin 25) ℝ :=
  physical ((1-t^2)/(1+t^2)) (2*t/(1+t^2))

theorem chart_circle (t : ℝ) :
    ((1-t^2)/(1+t^2))*((1-t^2)/(1+t^2)) +
      (2*t/(1+t^2))*(2*t/(1+t^2)) = 1 := by
  have hn : 1 + t^2 ≠ 0 := by nlinarith [sq_nonneg t]
  field_simp [hn]; ring

private theorem horner_three (a b c : ℤ) (t : ℝ) :
    (polyOfThree [a,b,c]).eval₂ (Rat.castHom ℝ) t =
      [a,b,c].foldr (fun x y => (x : ℝ) + t*y) 0 := by
  simp only [polyOfThree, Polynomial.eval₂_add, Polynomial.eval₂_monomial]
  simp
  ring

theorem cleared_entry (r : Fin 30) (c : Fin 25) (t : ℝ) :
    (polyOfThree (chartCoefficients r c)).eval₂ (Rat.castHom ℝ) t =
      (1+t^2) * physicalAt t r c := by
  obtain ⟨⟨p,d⟩, rfl⟩ := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).surjective r
  obtain ⟨⟨h,j⟩, rfl⟩ := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).surjective c
  unfold physicalAt
  rw [physical_entry _ _ (chart_circle t), ← chart_at_labels]
  simp only [chartCoefficients, Equiv.symm_apply_apply]
  apply horner_three

theorem cleared_determinant (m : Mark) (t : ℝ) :
    (markedPolynomial m).det.eval₂ (Rat.castHom ℝ) t =
      (1+t^2)^21 * ((physicalAt t).submatrix (rmap m) (cmap m)).det := by
  let E := Polynomial.eval₂RingHom (Rat.castHom ℝ) t
  have hm : E.mapMatrix (markedPolynomial m) =
      (1+t^2) • (physicalAt t).submatrix (rmap m) (cmap m) := by
    apply Matrix.ext
    intro i j
    exact cleared_entry (rmap m i) (cmap m j) t
  change E (markedPolynomial m).det = _
  rw [RingHom.map_det, hm, Matrix.det_smul, Fintype.card_fin]

theorem entry_degree_le_two (v : List ℤ) : (polyOfThree v).natDegree ≤ 2 := by
  unfold polyOfThree
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_monomial_le _ (m := 0)).trans (by decide)
    · exact (Polynomial.natDegree_monomial_le _ (m := 1)).trans (by decide)
  · exact Polynomial.natDegree_monomial_le _

end BHP6.SignedBase
