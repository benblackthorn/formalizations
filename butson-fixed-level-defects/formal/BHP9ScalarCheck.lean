module

public import BHP9FifthTransport
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

public section

/- A one-way integer check of the *same* returned scalar, before station five. -/
noncomputable section
namespace BHP9.Packing.Scalar

open Fifth
open Butson.SheetMeasure.Physical (Balanced)

/-- Positive square root of three viewed as a complex number. -/
@[expose] def radical : ℂ := (Real.sqrt 3 : ℝ)
/-- Primitive twelfth root in the quadratic expression `(√3+i)/2`. -/
@[expose] def root : ℂ := (radical + Complex.I) / 2

private theorem square : radical ^ 2 = 3 := by
  have h := congrArg (fun x : ℝ => (x : ℂ))
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  simpa only [radical, Complex.ofReal_pow, Complex.ofReal_ofNat] using h

theorem cube : root ^ 3 = Complex.I := by
  calc
    root ^ 3 = Complex.I + ((radical + 3*Complex.I) * (radical^2 - 3) +
        (3*radical + Complex.I) * (Complex.I^2 + 1)) / 8 := by unfold root; ring
    _ = _ := by rw [square, Complex.I_sq]; ring

private theorem fifth : root ^ 5 = (-radical + Complex.I) / 2 := by
  calc
    root ^ 5 = root ^ 3 * root ^ 2 := by ring
    _ = (-radical + Complex.I) / 2 + (Complex.I * (radical^2 - 3) +
        (2*radical + Complex.I) * (Complex.I^2 + 1)) / 4 := by rw [cube]; unfold root; ring
    _ = _ := by rw [square, Complex.I_sq]; ring

/-- Real value of a quadratic numerator divided by an integer. -/
@[expose] def value (a b d : ℤ) : ℝ := ((a : ℝ) + b * Real.sqrt 3) / d

private theorem cast_value (a b d : ℤ) :
    (value a b d : ℂ) = ((a : ℂ) + b * radical) / d := by
  simp [value, radical]

private theorem conjugate {ζ : ℂ} (hz : IsPrimitiveRoot ζ 12) (a b d : ℤ)
    (h : IsIntegral ℤ (((a : ℂ) + b * radical) / d)) :
    IsIntegral ℤ (((a : ℂ) + b * (-radical)) / d) := by
  obtain ⟨f, g, e⟩ := embeddings hz
  have h₄ : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have z := e root (by rw [show (12 : ℕ) = 3*4 from rfl, pow_mul, cube, h₄])
  have i := e Complex.I (by rw [show (12 : ℕ) = 4*3 from rfl, pow_mul, h₄, one_pow])
  rw [fifth] at z
  rw [show Complex.I ^ 5 = Complex.I by rw [pow_succ, h₄, one_mul]] at i
  have r := (z.add z).sub i
  rw [show root + root - Complex.I = radical by unfold root; ring,
    show (-radical + Complex.I)/2 + (-radical + Complex.I)/2 - Complex.I =
      -radical by ring] at r
  have rev : Link g f (-radical) radical := by
    intro ρ
    obtain ⟨u, hu, hv⟩ := r ρ
    exact ⟨u, hv, hu⟩
  have c (n : ℤ) : Link g f (n : ℂ) (n : ℂ) :=
    fun ρ => ⟨(n : IntermediateField.adjoin ℚ ({ζ} : Set ℂ)), by simp, by simp⟩
  rw [div_eq_mul_inv] at h ⊢
  exact (((c a).add ((c b).mul rev)).mul (c d).inv).integral h

private theorem integral_div {n d : ℤ} (hd : d ≠ 0)
    (h : IsIntegral ℤ ((n : ℂ) / d)) : d ∣ n := by
  have hi : IsIntegral ℤ (↑((n : ℚ) / d) : ℂ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using h
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_ratCast_iff.mp hi)
  have hk' : (k : ℚ) = (n : ℚ) / d := by simpa using hk
  have hq : (n : ℚ) = (d : ℚ) * (k : ℚ) := by
    rw [hk', mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hd : (d : ℚ) ≠ 0)]
  exact ⟨k, by exact_mod_cast hq⟩

/-- Divisibility conditions on trace and norm required for algebraic integrality. -/
abbrev IntegralChecks (a b d : ℤ) : Prop := d ∣ 2*a ∧ d^2 ∣ a^2 - 3*b^2

theorem necessary {ζ : ℂ} (hz : IsPrimitiveRoot ζ 12) (a b d : ℤ) (hd : d ≠ 0)
    (h : IsIntegral ℤ (value a b d : ℂ)) : IntegralChecks a b d := by
  rw [cast_value] at h
  have k := conjugate hz a b d h
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  constructor
  · apply integral_div hd
    have e : ((↑(2*a) : ℂ) / d) =
        ((a : ℂ) + b * radical) / d + ((a : ℂ) + b * (-radical)) / d := by
      push_cast; ring
    rw [e]
    exact h.add k
  · apply integral_div (pow_ne_zero 2 hd)
    have e : (((a^2 - 3*b^2 : ℤ) : ℂ) / ((d^2 : ℤ) : ℂ)) =
        (((a : ℂ) + b * radical) / d) * (((a : ℂ) + b * (-radical)) / d) := by
      calc
        _ = ((a : ℂ)^2 - radical^2 * (b : ℂ)^2) / (d : ℂ)^2 := by
          rw [square]
          push_cast; ring
        _ = _ := by field_simp; ring
    rw [e]
    exact h.mul k

theorem first {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
    (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H) (c₀ c₁ c₂ c₃ : ℤ)
    (tr : 1296 * (fourth H hz ht hb false).trace =
      (c₀ : ℂ) + c₁ * root + c₂ * root^2 + c₃ * root^3)
    (h₂ : c₂ = 0) (h₁ : c₁ = -2*c₃)
    (bad : ¬ IntegralChecks (c₀-30*1296) (-c₃) 3888)
    (ann : cubic (fourth H hz ht hb false) (value (c₀-30*1296) (-c₃) 3888 : ℂ)) :
    Spectral (fourth H hz ht hb false) (value (c₀-30*1296) (-c₃) 3888) := by
  refine ⟨?_, ann, fun hi => bad (necessary hz _ _ 3888 (by norm_num) hi)⟩
  rw [h₂, h₁, cube] at tr
  rw [cast_value]
  calc
    _ = 1296 * (fourth H hz ht hb false).trace / 1296 := by ring
    _ = _ := by rw [tr]; unfold root; push_cast; ring

end BHP9.Packing.Scalar
end
