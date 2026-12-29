module

public import Cyc22SquarePrimeCut

/-! Pascal cancellation over the integers, before specializing any root. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Nth power of one plus the polynomial variable. -/
@[expose] noncomputable def kernel (n : ℕ) : ℤ[X] := (1 + X) ^ n

theorem kernel_zero (n : ℕ) : (kernel n).coeff 0 = 1 := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    rw [kernel, pow_succ, mul_add, mul_one, coeff_add, coeff_mul_X_zero, add_zero]
    exact ih

theorem kernel_step (n j : ℕ) : (kernel (n + 1)).coeff (j + 1) =
    (kernel n).coeff (j + 1) + (kernel n).coeff j := by
  simp only [kernel, pow_succ, mul_add, mul_one, coeff_add, coeff_mul_X]

theorem kernel_price (n j : ℕ) : ((j : ℤ) + 1) * (kernel n).coeff (j + 1) =
    ((n : ℤ) - j) * (kernel n).coeff j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [kernel, Polynomial.coeff_one]
    | succ j => simp [kernel, Polynomial.coeff_one]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      rw [kernel_zero] at h
      rw [kernel_step, kernel_zero, kernel_zero, Nat.cast_succ]
      simp only [Nat.cast_zero] at h ⊢
      linear_combination h
    | succ j =>
      rw [kernel_step, kernel_step, Nat.cast_succ, Nat.cast_succ]
      have h := ih (j + 1)
      rw [Nat.cast_succ] at h
      linear_combination h + ih j

/-- Integer power sum with weights on a finite residue set. -/
@[expose] def moments (Z : Keys) (m : F → ℤ) (k : ℕ) : ℤ :=
  ∑ x ∈ Z, m x * (x.val : ℤ) ^ k

/-- Kernel sum weighted by integer powers of the site representatives. -/
@[expose] noncomputable def layer (Z : Keys) (m : F → ℤ) (y : F) (k j : ℕ) : ℤ :=
  ∑ x ∈ Z, m x * (x.val : ℤ) ^ k * (kernel (x.val * y.val)).coeff j

theorem layer_zero (Z : Keys) (m : F → ℤ) (y : F) (k : ℕ) :
    layer Z m y k 0 = moments Z m k := by
  simp only [layer, kernel_zero, mul_one, moments]

theorem layer_step (Z : Keys) (m : F → ℤ) (y : F) (k j : ℕ) :
    ((j : ℤ) + 1) * layer Z m y k (j + 1) =
      y.val * layer Z m y (k + 1) j - j * layer Z m y k j := by
  simp only [layer, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pow_succ]
  have h := kernel_price (x.val * y.val) j
  rw [Nat.cast_mul] at h
  linear_combination (m x * (x.val : ℤ) ^ k) * h

theorem layer_low {Z : Keys} {m : F → ℤ} {r : ℕ}
    (h : ∀ k < r, moments Z m k = 0) (y : F) (k j : ℕ) (hk : k + j < r) :
    layer Z m y k j = 0 := by
  induction j generalizing k with
  | zero => exact (layer_zero _ _ _ _).trans (h k (by omega))
  | succ j ih =>
    have e := layer_step Z m y k j
    rw [ih (k + 1) (by omega), ih k (by omega), mul_zero, mul_zero, sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by omega)

theorem layer_top {Z : Keys} {m : F → ℤ} {r : ℕ}
    (h : ∀ k < r, moments Z m k = 0) (y : F) (k j : ℕ) (hk : k + j = r) :
    (j.factorial : ℤ) * layer Z m y k j = (y.val : ℤ) ^ j * moments Z m r := by
  induction j generalizing k with
  | zero =>
    have ek : k = r := by omega
    rw [layer_zero, ek, pow_zero, Nat.factorial_zero, Nat.cast_one]
  | succ j ih =>
    have e := layer_step Z m y k j
    rw [layer_low h y k j (by omega), mul_zero, sub_zero] at e
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    linear_combination (j.factorial : ℤ) * e + (y.val : ℤ) * ih (k + 1) (by omega)

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
