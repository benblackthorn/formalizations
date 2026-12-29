module

public import Cyc22ReverseOverlapConvolution

/-! Encode the three readbacks of the reduced determinant, with its genuine common factor. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming rootProduct → mass

/-- Only the constant c is independent of x and lost when the first two moments vanish. -/
@[expose] noncomputable def slope (H : Keys) (p c x : F) : F :=
  (-p / 20) * x ^ 2 + (p * (∑ z ∈ H, z) / 30) * x + c

/-- Readbacks at the first three degrees of the same family B of reduced determinants. -/
structure Extracted (H : Keys) (B : F → F[X]) (p c d : F) : Prop where
  nz : d ≠ 0
  base : ∀ x, (B x).coeff 0 = d * mass H x
  linear : ∀ x, (B x).coeff 1 = 0
  quadratic : ∀ x, (B x).coeff 2 = slope H p c x * (d * mass H x)

variable {H : Keys} {B : F → F[X]} {p c d : F}

theorem Extracted.base_layer (a : Extracted H B p c d) (Y : Keys) (j : ℕ) :
    layer Y B j 0 = d * moment H Y j := by
  rw [layer, moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [a.base, mass, mul_left_comm]

theorem Extracted.zero_layer (a : Extracted H B p c d) (Y : Keys) (j : ℕ) :
    layer Y B j 1 = 0 := by
  simp only [layer, a.linear, mul_zero, Finset.sum_const_zero]

theorem Extracted.curved (a : Extracted H B p c d) (Y : Keys) (j : ℕ) :
    layer Y B j 2 = d *
      ((-p / 20) * moment H Y (j+2) +
        (p * (∑ z ∈ H, z) / 30) * moment H Y (j+1) + c * moment H Y j) := by
  generalize e : p * (∑ z ∈ H, z) / 30 = b
  simp only [layer, moment, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [a.quadratic, slope, e, mass, pow_add, pow_add]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
