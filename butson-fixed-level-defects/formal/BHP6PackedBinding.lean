module

public import BHP6PhysicalBudget
public import BHP6ArchivedMinorCoefficients
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace BHP6.SignedBase

open Matrix Polynomial
open scoped BigOperators Polynomial
open BHP6.Dita.RawChart BHP6.MarkedTraceInput

/-- Evaluation base large enough to separate bounded integer coefficients. -/
@[expose] def packedBase : ℤ := 2^100

/-- Evaluate an ascending coefficient list at the fixed integral base. -/
@[expose] def atBase (xs : List ℤ) : ℤ :=
  xs.foldr (fun a t => a + packedBase * t) 0

/-- Evaluate the chosen polynomial submatrix at the integral base. -/
@[expose] def packedMatrix (m : Mark) : Matrix (Fin 21) (Fin 21) ℤ :=
  Matrix.of fun i j => atBase (chartCoefficients (rmap m i) (cmap m j))

/-- Evaluate the proposed determinant coefficients at the same base. -/
@[expose] def packedTarget (m : Mark) : ℤ := atBase (archivedCoefficients m)

theorem archive_budget (m : Mark) (n : ℕ) :
    |(ofCoeffList (archivedCoefficients m)).coeff n| ≤ (2 : ℤ)^32 := by
  have one : ∀ k, |(1 : ℤ[X]).coeff k| ≤ 1 := by
    intro k
    rw [coeff_one]
    split <;> simp
  have h := budget_mul (archivedCoefficients m) one n
  rw [mul_one, mul_one] at h
  have size : budget (archivedCoefficients m) ≤ (2 : ℤ)^32 := by
    cases m <;> decide
  exact h.trans size

private theorem atBase_eq (xs : List ℤ) : (ofCoeffList xs).eval packedBase = atBase xs := by
  induction xs with
  | nil => simp [atBase]
  | cons a xs ih =>
      rw [ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X, ih]
      rfl

theorem packed_matrix (m : Mark) :
    (Polynomial.evalRingHom packedBase).mapMatrix (integerMarked m) = packedMatrix m := by
  apply Matrix.ext
  intro i j
  exact atBase_eq (chartCoefficients (rmap m i) (cmap m j))

private theorem cast_three (a b c : ℤ) :
    (Polynomial.mapRingHom (Int.castRingHom ℚ)) (ofCoeffList [a,b,c]) =
      polyOfThree [a,b,c] := by
  change (ofCoeffList [a,b,c]).map (Int.castRingHom ℚ) =
    monomial 0 (a : ℚ) + monomial 1 (b : ℚ) + monomial 2 (c : ℚ)
  rw [Polynomial.map_ofCoeffList, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp [ofCoeffList_cons]; ring

theorem cast_marked (m : Mark) :
    (Polynomial.mapRingHom (Int.castRingHom ℚ)).mapMatrix (integerMarked m) =
      markedPolynomial m := by
  apply Matrix.ext
  intro i j
  let r := rmap m i
  let c := cmap m j
  change (Polynomial.mapRingHom (Int.castRingHom ℚ)) (ofCoeffList (chartCoefficients r c)) =
    polyOfThree (chartCoefficients r c)
  obtain ⟨⟨p,d⟩, hr⟩ := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).surjective r
  obtain ⟨⟨u,v⟩, hc⟩ := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).surjective c
  rw [← hr, ← hc]
  simp only [chartCoefficients, Equiv.symm_apply_apply]
  apply cast_three

theorem cast_archive (m : Mark) :
    (Polynomial.mapRingHom (Int.castRingHom ℚ)) (ofCoeffList (archivedCoefficients m)) =
      archivedPolynomial m := by
  classical
  change (ofCoeffList (archivedCoefficients m)).map (Int.castRingHom ℚ) = _
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_ofCoeffList]
  by_cases hn : n < 43
  · let j : Fin 43 := ⟨n, hn⟩
    unfold archivedPolynomial
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hij
      have hv : i.val ≠ n := fun e => hij (Fin.ext e)
      simp [Polynomial.coeff_monomial, Ne.symm hv]
    · simp
  · have len : (archivedCoefficients m).length ≤ 43 := by cases m <;> decide
    have too : (archivedCoefficients m).length ≤ n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by have h := archived_degree_bound m; omega : (archivedPolynomial m).natDegree < n)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none too]

/-- One exact integer determinant per original ordered mark suffices.
The remaining premise is not a rank, a nonzero test, or an archive replay. -/
theorem bind_packed (m : Mark) (h : (packedMatrix m).det = packedTarget m) :
    (markedPolynomial m).det = archivedPolynomial m := by
  have hB : (Nat.factorial 21 : ℤ) * 2^21 + 2^32 < packedBase := by decide
  have he : (integerMarked m).det.eval packedBase =
      (ofCoeffList (archivedCoefficients m)).eval packedBase := by
    change (Polynomial.evalRingHom packedBase) (integerMarked m).det = _
    rw [RingHom.map_det, packed_matrix, atBase_eq]
    exact h
  have eqZ := unique_of_eval (determinant_budget m) (archive_budget m) hB he
  have eqQ := congrArg (Polynomial.mapRingHom (Int.castRingHom ℚ)) eqZ
  rw [RingHom.map_det, cast_marked, cast_archive] at eqQ
  exact eqQ

end BHP6.SignedBase
