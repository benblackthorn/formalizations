module

public import BHP6PackedPhysicalReal
import Mathlib.Algebra.Polynomial.BigOperators

public section

namespace BHP6.SignedBase

open Matrix Polynomial
open scoped BigOperators Polynomial
open BHP6.Dita.RawChart BHP6.MarkedTraceInput

/-- Entrywise quadratic coefficient, including zero when a particular
entry has smaller degree. Using leadingCoeff here would be incorrect. -/
@[expose] noncomputable def topRows (m : Mark) : Matrix (Fin 21) (Fin 21) ℚ :=
  Matrix.of fun i j => (markedPolynomial m i j).coeff 2

private theorem top_coefficient {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ[X])
    (bound : ∀ i j, (A i j).natDegree ≤ 2) :
    A.det.coeff (k * 2) = (A.map (fun p => p.coeff 2)).det := by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hh := Polynomial.coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin k))
    (fun i => A (σ i) i) 2
    (fun i _ => bound (σ i) i)
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  calc
    _ = Equiv.Perm.sign σ • (∏ i, A (σ i) i).coeff (k * 2) :=
      AddMonoidAlgebra.coeff_smul_apply (R := ℚ) (Equiv.Perm.sign σ)
        (∏ i, A (σ i) i) (k * 2)
    _ = _ := congrArg (fun z : ℚ => Equiv.Perm.sign σ • z) hh

/-- The coefficient of degree 42 comes from taking the quadratic term in
all 21 entries of each product; no other degree choices contribute. -/
theorem coeff42 (m : Mark) : (markedPolynomial m).det.coeff 42 = (topRows m).det := by
  have e : (markedPolynomial m).map (fun p => p.coeff 2) = topRows m := by
    apply Matrix.ext
    intro i j
    rfl
  rw [← e, show 42 = 21 * 2 by rfl]
  exact top_coefficient (markedPolynomial m)
    (fun i j => entry_degree_le_two (chartCoefficients (rmap m i) (cmap m j)))

private theorem top_entry (r : Fin 30) (c : Fin 25) :
    (Rat.castHom ℝ) ((polyOfThree (chartCoefficients r c)).coeff 2) =
      physical (-1) 0 r c := by
  obtain ⟨⟨p,d⟩, rfl⟩ := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).surjective r
  obtain ⟨⟨h,j⟩, rfl⟩ := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).surjective c
  rw [physical_entry (-1) 0 (by norm_num)]
  simp only [chartCoefficients, Equiv.symm_apply_apply]
  simp only [polyOfThree, Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num [BHP6.Dita.RawChart.scalar]; ring

/-- The same second labelled minor witnesses the point omitted by the
rational circle chart. This is an equality of signed determinants, not
just of ranks, and requires no third determinant computation. -/
theorem missed_second :
    ((physical (-1) 0).submatrix (rmap .second) (cmap .second)).det = -4 := by
  have hmap : (Rat.castHom ℝ).mapMatrix (topRows .second) =
      (physical (-1) 0).submatrix (rmap .second) (cmap .second) := by
    apply Matrix.ext
    intro i j
    exact top_entry (rmap .second i) (cmap .second j)
  rw [← hmap, ← RingHom.map_det, ← coeff42, packed_second, archive_digit]
  have val : ((archivedCoefficients .second).getD 42 0 : ℚ) = -4 := by decide
  rw [val]; norm_num

end BHP6.SignedBase
