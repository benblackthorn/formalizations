module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

/-! Integer coefficient comparison at a primitive eleventh root. No matrix data or finite-field
evaluation enters this receiver. -/

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Phi11

/-- Interpret a vector as the coefficients, in increasing exponent order. -/
@[expose] noncomputable def ofCoeffVector {n : ℕ} (c : Fin n → ℤ) : Polynomial ℤ :=
  ∑ i : Fin n, C (c i) * X ^ i.val

/-- The ten integer differences that the checker compares. -/
@[expose] def normalize11 (c : Fin 11 → ℤ) (i : Fin 10) : ℤ :=
  c i.castSucc - c (Fin.last 10)

private theorem coeff_ofCoeffVector_at {n : ℕ} (c : Fin n → ℤ) (i : Fin n) :
    (ofCoeffVector c).coeff i.val = c i := by
  rw [ofCoeffVector, finsetSum_coeff]
  calc
    _ = (C (c i) * X ^ i.val).coeff i.val := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ hji
      have hij : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right hij]
    _ = _ := by rw [coeff_C_mul_X_pow, ite_eq_left rfl]

private theorem coeff_ofCoeffVector_outside {n : ℕ} (c : Fin n → ℤ)
    {j : ℕ} (hj : n ≤ j) : (ofCoeffVector c).coeff j = 0 := by
  rw [ofCoeffVector, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hji : j ≠ i.val := ne_of_gt (lt_of_lt_of_le i.isLt hj)
  rw [coeff_C_mul_X_pow, ite_eq_right hji]

private theorem ofCoeffVector_normalize11 (c : Fin 11 → ℤ) :
    ofCoeffVector (normalize11 c) =
      ofCoeffVector c - C (c (Fin.last 10)) * cyclotomic 11 ℤ := by
  have hgeom : (∑ i : Fin 11, (X : Polynomial ℤ) ^ i.val) = cyclotomic 11 ℤ := by
    let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
    calc
      _ = ∑ j ∈ Finset.range 11, (X : Polynomial ℤ) ^ j :=
        (Finset.sum_range (n := 11) (fun j => (X : Polynomial ℤ) ^ j)).symm
      _ = _ := (cyclotomic_prime ℤ 11).symm
  calc
    ofCoeffVector (normalize11 c) =
        ofCoeffVector (fun i : Fin 11 => c i - c (Fin.last 10)) := by
      simp only [ofCoeffVector]
      rw [Fin.sum_univ_castSucc (n := 10)]
      simp only [normalize11, Fin.val_castSucc, sub_self, map_zero, zero_mul, add_zero]
    _ = ofCoeffVector c - ∑ i : Fin 11, C (c (Fin.last 10)) * X ^ i.val := by
      simp only [ofCoeffVector, map_sub, sub_mul, Finset.sum_sub_distrib]
    _ = _ := by rw [← Finset.mul_sum, hgeom]

variable {K : Type*} [Field K] [CharZero K] {ζ : K}

private theorem aeval_zero_iff_phi11_dvd (hζ : IsPrimitiveRoot ζ 11)
    (P : Polynomial ℤ) : aeval ζ P = 0 ↔ cyclotomic 11 ℤ ∣ P := by
  have hpos : 0 < (11 : ℕ) := Nat.zero_lt_succ 10
  rw [cyclotomic_eq_minpoly hζ hpos]
  exact minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hpos) P

private theorem aeval_normalize11 (hζ : IsPrimitiveRoot ζ 11) (c : Fin 11 → ℤ) :
    aeval ζ (ofCoeffVector (normalize11 c)) = aeval ζ (ofCoeffVector c) := by
  have hφ : aeval ζ (cyclotomic 11 ℤ) = 0 :=
    (aeval_zero_iff_phi11_dvd hζ _).2 (dvd_refl _)
  rw [ofCoeffVector_normalize11, map_sub, map_mul, hφ, mul_zero, sub_zero]

/-- Equality of the ten integer differences is exactly equality of the
represented degree-at-most-ten integer polynomials at a primitive eleventh root. -/
theorem normalize11_eq_iff_aeval_eq (hζ : IsPrimitiveRoot ζ 11) (c d : Fin 11 → ℤ) :
    normalize11 c = normalize11 d ↔
      aeval ζ (ofCoeffVector c) = aeval ζ (ofCoeffVector d) := by
  constructor
  · intro h
    rw [← aeval_normalize11 hζ c, ← aeval_normalize11 hζ d, h]
  · intro h
    have heval : aeval ζ (ofCoeffVector (normalize11 c)) =
        aeval ζ (ofCoeffVector (normalize11 d)) :=
      (aeval_normalize11 hζ c).trans (h.trans (aeval_normalize11 hζ d).symm)
    have hzero :
        aeval ζ (ofCoeffVector (normalize11 c) - ofCoeffVector (normalize11 d)) = 0 := by
      rw [map_sub, heval, sub_self]
    have hdiv := (aeval_zero_iff_phi11_dvd hζ _).1 hzero
    have hdeg : (ofCoeffVector (normalize11 c) - ofCoeffVector (normalize11 d)).degree <
        (cyclotomic 11 ℤ).degree := by
      rw [degree_cyclotomic, Nat.totient_prime Nat.prime_eleven]
      apply (degree_lt_iff_coeff_zero _ 10).2
      intro j hj
      rw [coeff_sub, coeff_ofCoeffVector_outside (normalize11 c) hj,
        coeff_ofCoeffVector_outside (normalize11 d) hj, sub_self]
    have heq : ofCoeffVector (normalize11 c) = ofCoeffVector (normalize11 d) :=
      sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdiv hdeg)
    funext i
    simpa only [coeff_ofCoeffVector_at] using congrArg (fun P : Polynomial ℤ => P.coeff i.val) heq

end Legendre.Kary.Signed.Cyclic22Phi11
