module

import Cyc22PaleySevenFiveFivePowers
public import Cyc22ReverseOverlapTwoMoments

/-! In the fourth equality keep the entire linear term with one common scalar. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {H Y D : Keys} {B : F → F[X]} {p c d : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming solve_zero → drop_scale

theorem Extracted.cubic_eq (a : Extracted H B p c d) (f : Flat Y D B)
    (m₁ : moment H Y 1 = 0) (m₂ : moment H Y 2 = 0) {t u : F} (ht : t ∈ D) (hu : u ∈ D) :
    moment H Y 3 * (t^3/6 + (-p/20)*t) = moment H Y 3 * (u^3/6 + (-p/20)*u) := by
  have e : layer Y B 1 2 = d * ((-p / 20) * moment H Y 3) := by
    rw [a.curved]
    change d * ((-p/20) * moment H Y 3 + (p * (∑ z ∈ H, z) / 30) * moment H Y 2 +
      c * moment H Y 1) = _
    rw [m₂, m₁]
    ring
  have k := f.three ht hu
  rw [e, a.zero_layer, a.base_layer] at k
  apply sub_eq_zero.mp
  apply drop_scale a.nz
  calc
    _ = (t-u) * (d * ((-p / 20) * moment H Y 3)) + (t^2-u^2)/2 * 0 +
        (t^3-u^3)/6 * (d * moment H Y 3) := by ring
    _ = 0 := k

theorem Extracted.quartic_eq (a : Extracted H B p c d) (f : Flat Y D B)
    (m₂ : moment H Y 2 = 0) {t u : F} (ht : t ∈ D) (hu : u ∈ D) :
    fourth H Y p (layer Y B 1 3 / d) t = fourth H Y p (layer Y B 1 3 / d) u := by
  have e : layer Y B 2 2 = d *
      ((-p/20) * moment H Y 4 + (p * (∑ z ∈ H, z) / 30) * moment H Y 3) := by
    rw [a.curved, m₂, mul_zero, add_zero]
  have k := f.four ht hu
  rw [e, a.zero_layer, a.base_layer] at k
  have h : d * (layer Y B 1 3 / d) = layer Y B 1 3 :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ a.nz)
  apply sub_eq_zero.mp
  apply drop_scale a.nz
  calc
    _ = (t-u) * (d * (layer Y B 1 3 / d)) +
        (t^2-u^2)/2 * (d *
          ((-p/20) * moment H Y 4 + (p * (∑ z ∈ H, z) / 30) * moment H Y 3)) +
        (t^3-u^3)/6 * 0 + (t^4-u^4)/24 * (d * moment H Y 4) := by
          unfold fourth
          ring
    _ = 0 := by rw [h]; exact k

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
