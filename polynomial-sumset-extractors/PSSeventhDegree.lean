module

public import PolynomialSums
import PSEvalProofs
import Mathlib.Algebra.CharP.Lemmas

/-! The squarefree expansion of a binary linear form applied to a seventh power. -/

public section
namespace PolynomialSums.Seventh

/-- The three Frobenius factors of the seventh power give degree at most three. -/
theorem degree_three {n : ℕ} {K : Type} [Field K] [Algebra F K]
    (e : V n ≃ₗ[F] K) (T : K →ₗ[F] F) :
    ∃ f : Coeff n 3, ∀ x, eval f x = T ((e x) ^ 7) := by
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (algebraMap F K), CharP.cast_eq_zero, map_zero])
  let b (i : Fin n) := e (Pi.single i 1)
  -- Each triple chooses one coordinate from each factor, possibly with repetitions.
  let c (j : Fin 3 → Fin n) := T (∏ r, b (j r) ^ 2 ^ r.val)
  choose p hp using fun j : Fin 3 → Fin n =>
    exists_eval_prod_affine (a := n) (D := 3) Finset.univ
      (fun r => AffineMap.proj (j r)) (by simp)
  refine ⟨∑ j, c j • p j, fun x => ?_⟩
  have power : (e x) ^ 7 = ∏ r : Fin 3, (e x) ^ 2 ^ r.val := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_three]
    rfl
  have expand (r : Fin 3) : (e x) ^ 2 ^ r.val = ∑ i, x i • (b i ^ 2 ^ r.val) := by
    have bit : ∀ (a : F) (s : Fin 3), a ^ 2 ^ s.val = a := by decide
    rw [congrArg e (pi_eq_sum_univ' x), map_sum, sum_pow_char_pow]
    simp only [map_smul, smul_pow, bit, b]
  rw [eval_sum_smul, power]
  simp_rw [expand]
  rw [Fintype.prod_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp, Finset.prod_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

end PolynomialSums.Seventh
