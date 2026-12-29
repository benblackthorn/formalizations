module

public import Cyc22FactorialPrimeSignedLift
public import Cyc22ActualCentralResidualCorank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- A square selection of the original positive-exponent Fourier table. -/
@[expose] def c22OrbitPowerTable {R : Type*} [CommRing R] {n : ℕ}
    (z : R) (u v : Fin n → Fin 22) : Matrix (Fin n) (Fin n) R :=
  fun i j => z ^ ((u i).val * (v j).val)

private def c22OrbitExponent {n : ℕ} (u v : Fin n → Fin 22)
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, (u (σ i)).val * (v i).val

private def c22OrbitExponentBin {n : ℕ} (u v : Fin n → Fin 22)
    (σ : Equiv.Perm (Fin n)) : Fin 11 :=
  ⟨c22OrbitExponent u v σ % 11, Nat.mod_lt _ (by decide)⟩

private def c22OrbitSignedTerm {n : ℕ} (u v : Fin n → Fin 22)
    (σ : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ c22OrbitExponent u v σ

private theorem c22OrbitSignedTerm_bound {n : ℕ} (u v : Fin n → Fin 22)
    (σ : Equiv.Perm (Fin n)) : |c22OrbitSignedTerm u v σ| ≤ 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [c22OrbitSignedTerm, h, abs_pow]

private theorem c22OrbitPowerTable_expand {R : Type*} [CommRing R] {n : ℕ}
    (z : R) (hz : z ^ 11 = 1) (u v : Fin n → Fin 22) :
    (c22OrbitPowerTable (-z) u v).det =
      ∑ σ : Equiv.Perm (Fin n), (c22OrbitSignedTerm u v σ : R) *
        z ^ (c22OrbitExponentBin u v σ).val := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ((Equiv.Perm.sign σ : ℤ) : R) *
    (∏ i : Fin n, (-z) ^ ((u (σ i)).val * (v i).val)) = _
  rw [Finset.prod_pow_eq_pow_sum]
  change ((Equiv.Perm.sign σ : ℤ) : R) * (-z) ^ c22OrbitExponent u v σ = _
  rw [show -z = (-1 : R) * z from (neg_one_mul z).symm, mul_pow,
    pow_eq_pow_mod (c22OrbitExponent u v σ) hz]
  simp only [c22OrbitSignedTerm, c22OrbitExponentBin, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, mul_assoc]

theorem c22OrbitPositiveRoot (q : C22ProjectiveRoot) :
    -(q.val ^ 12) = q.val := by
  have hs : (q.val ^ 11) ^ 2 = 1 := by
    rw [← pow_mul]
    exact q.property.pow_eq_one
  have hn : q.val ^ 11 ≠ 1 :=
    fun h => (show ¬ 22 ∣ 11 from by decide) (q.property.dvd_of_pow_eq_one 11 h)
  have hm : q.val ^ 11 = -1 := (sq_eq_one_iff.mp hs).resolve_left hn
  rw [show (12 : ℕ) = 11 + 1 from rfl, pow_succ, hm, neg_one_mul, neg_neg]

/-- Exact all-ten test on indexed positive Fourier minors of size at most eleven. -/
theorem c22OrbitPowerTable_det_zero_iff (q : C22ProjectiveRoot)
    {n : ℕ} (hn : n ≤ 11) (u v : Fin n → Fin 22) :
    (c22OrbitPowerTable q.val u v).det = 0 ↔
      ∀ j : Fin 10, (c22OrbitPowerTable (-c22OrbitRho j) u v).det = 0 := by
  have hz : IsPrimitiveRoot (q.val ^ 12) 11 :=
    q.property.pow_div_gcd 12 (by decide)
  have ht : (Finset.univ : Finset (Equiv.Perm (Fin n))).card < 39916801 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.factorial_le hn) (by decide)
  have he := c22OrbitPowerTable_expand (q.val ^ 12) hz.pow_eq_one u v
  rw [c22OrbitPositiveRoot q] at he
  rw [he, c22SignedAllTen_iff (q.val ^ 12) hz Finset.univ (c22OrbitExponentBin u v)
    (c22OrbitSignedTerm u v) (fun σ _ => c22OrbitSignedTerm_bound u v σ) ht]
  refine forall_congr' fun j => ?_
  rw [c22OrbitPowerTable_expand (c22OrbitRho j) (c22OrbitRho_pow_eleven j) u v]

/-- No alternate array: the left side is a minor of the original labelled matrix. -/
theorem c22OrderedFourierMinor_submatrix_det_zero_iff_allTen
    (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) {n : ℕ} (hn : n ≤ 11)
    (u : Fin n → ↥U) (v : Fin n → ↥V) :
    ((c22OrderedFourierMinor q U V).submatrix u v).det = 0 ↔
      ∀ j : Fin 10, (c22OrbitPowerTable (-c22OrbitRho j)
        (fun i => (u i).val) (fun i => (v i).val)).det = 0 := by
  have he : (c22OrderedFourierMinor q U V).submatrix u v =
      c22OrbitPowerTable q.val (fun i => (u i).val) (fun i => (v i).val) := by
    ext i j
    exact c22OrderedFourierMinor_entry q U V (u i) (v j)
  rw [he, c22OrbitPowerTable_det_zero_iff q hn]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
