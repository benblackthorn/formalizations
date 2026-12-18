module

public import ConductorDescent.Applications.OrbitArrays
public import ConductorDescent.Applications.TimeCharacter
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluation at primitive time characters

A pair of opposite turns evaluates as multiplication by a power
of the chosen primitive root plus the inverse power.
-/

public section

namespace ConductorDescent.Progression

open BinaryOverlap

variable {K : Type*} [Field K] [CharP K 5] {ω : K}

/-- Polynomial tested at an inner translation. -/
@[expose]
def innerValue (k : K) : K := 3 * k * (k ^ 2 + k + 2) * (k ^ 2 - 4)

/-- Polynomial tested at an outer translation. -/
@[expose]
def outerValue (k : K) : K := (k + 1) ^ 2 * (k ^ 2 + 2 * k + 4)

/-- Evaluate a residue vector in the time basis. -/
@[expose]
def value (ω : K) (v : Coeffs) : K :=
  ∑ i, ZMod.castHom (dvd_refl 5) K (v i) * χ ω i

theorem value_initial (ω : K) : value ω initial = 1 := by
  simp [value, initial, χ, apply_ite]

theorem value_last (hω : IsPrimitiveRoot ω 29) {v : Coeffs} {c : ZMod 5}
    (h : ∀ i, v i = 3 * initial i + c) : value ω v = 3 := by
  have he : ∑ i, χ ω i = 0 := by
    simpa [show (1 : ZMod 29) ≠ 0 by decide] using orthogonal hω 1
  simp only [value, h, map_add, map_mul, map_ofNat, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, he, mul_zero, add_zero]
  rw [← value, value_initial, mul_one]

private theorem value_turn (hω : IsPrimitiveRoot ω 29) (d : ZMod 29) (v : Coeffs) :
    value ω (turn d v) = (χ ω d + (χ ω d)⁻¹) * value ω v := by
  let m := ZMod.castHom (dvd_refl 5) K
  have hi : χ ω (-d) = (χ ω d)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← char_add hω, neg_add_cancel, char_zero]
  simp only [value, turn, map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => m (v (i - d)) * χ ω i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, char_add hω, m]
    ring
  rw [← Equiv.sum_comp (Equiv.addRight (-d)) (fun i => m (v (i + d)) * χ ω i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right, char_add hω, hi, m]
  ring

private theorem value_add (ω : K) (a b : Coeffs) :
    value ω (fun i => a i + b i) = value ω a + value ω b := by
  simp only [value, map_add, add_mul, Finset.sum_add_distrib]

private theorem value_sub (ω : K) (a b : Coeffs) :
    value ω (fun i => a i - b i) = value ω a - value ω b := by
  simp only [value, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem value_mul (ω : K) (s : ZMod 5) (a : Coeffs) :
    value ω (fun i => s * a i) = ZMod.castHom (dvd_refl 5) K s * value ω a := by
  simp only [value, map_mul, Finset.mul_sum, mul_assoc]

theorem value_inner (hω : IsPrimitiveRoot ω 29) (d : ZMod 29) (v : Coeffs) :
    value ω (innerFactor d v) = innerValue (χ ω d + (χ ω d)⁻¹) * value ω v := by
  simp only [innerFactor, value_mul, value_sub, value_add, value_turn hω, map_ofNat, innerValue]
  ring

theorem value_outer (hω : IsPrimitiveRoot ω 29) (d : ZMod 29) (v : Coeffs) :
    value ω (outerFactor d v) = outerValue (χ ω d + (χ ω d)⁻¹) * value ω v := by
  simp only [outerFactor, value_add, value_mul, value_turn hω, map_ofNat, outerValue]
  ring

end ConductorDescent.Progression
