module

import Cyc22IntegralExponent
public import Cyc22ReverseOverlapSixPowers
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Pass from vanishing coefficients to scalar moments on exactly the short-only rows. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.IntegralJet
  renaming sum_coeff → coeff_total

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

/-- Scalar contribution of the j-th wave coefficient at the two ordered frequencies. -/
@[expose] noncomputable def differenceAt (t u : F) (j : ℕ) : F :=
  (t ^ j - u ^ j) / (j.factorial : F)

/-- Weighting by x^j absorbs the x-factor in the translated character. -/
@[expose] noncomputable def layer (Y : Keys) (B : F → F[X]) (j k : ℕ) : F :=
  ∑ x ∈ Y, x ^ j * (B x).coeff k

/-- The same ordered sum has no coefficient of degree at most four. -/
abbrev Flat (Y D : Keys) (B : F → F[X]) : Prop :=
  ∀ t ∈ D, ∀ u ∈ D, ∀ n : ℕ, n ≤ 4 →
    (∑ x ∈ Y, (pulse (x*t) - pulse (x*u)) * B x).coeff n = 0

theorem pair_coeff (x t u : F) (B : F[X]) {n : ℕ} (hn : n ≤ 4) :
    ((pulse (x*t) - pulse (x*u)) * B).coeff n =
      ∑ j ∈ Finset.range (n+1), differenceAt t u j * (x ^ j * B.coeff (n-j)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (pulse (x*t) - pulse (x*u)).coeff j * B.coeff k)]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ 5 := by
    have hj' := Finset.mem_range.mp hj
    omega
  simp only [coeff_sub, pulse, fun a => coeff_pow a h, differenceAt, mul_pow]
  ring

theorem Flat.layers {Y D : Keys} {B : F → F[X]} (f : Flat Y D B)
    {t u : F} (ht : t ∈ D) (hu : u ∈ D) {n : ℕ} (hn : n ≤ 4) :
    (∑ j ∈ Finset.range (n+1), differenceAt t u j * layer Y B j (n-j)) = 0 := by
  have h := f t ht u hu n hn
  rw [coeff_total] at h
  simp only [fun x => pair_coeff x t u (B x) hn] at h
  rw [Finset.sum_comm] at h
  simpa only [layer, Finset.mul_sum] using h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
