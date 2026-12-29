module

public import BHP9CircleOrbit
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

public section

/- The frequency is genuine: a torsion phase and its inverse would have
   algebraically integral sum. No floating-point angle estimate is needed. -/
noncomputable section
namespace BHP9.Packing
open scoped Real ComplexConjugate

theorem phase_pair (a : ℝ) :
    phase a + phase (-a) = 2 * (Real.cos a : ℂ) := by
  unfold phase
  rw [Complex.ofReal_neg, Complex.ofReal_cos, Complex.two_cos]

theorem phase_inverse (a : ℝ) : phase a * phase (-a) = 1 := by
  rw [← phase_add, add_neg_cancel, phase_zero]

private theorem period_power {a : ℝ} {m : ℤ} {n : ℕ}
    (h : (n : ℝ)*a = (m : ℝ)*(2*π)) : phase a ^ n = 1 := by
  have hc := congrArg (fun t : ℝ => (t : ℂ)) h
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast,
    Complex.ofReal_ofNat] at hc
  rw [phase, ← Complex.exp_natCast_mul, ← mul_assoc, hc, mul_assoc,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem sum_integral {a : ℝ} {n : ℕ} (hn : 0 < n) (h : phase a ^ n = 1) :
    IsIntegral ℤ (phase a + phase (-a)) := by
  have h' : phase (-a) ^ n = 1 := by rw [phase_neg, ← map_pow, h, map_one]
  apply IsIntegral.add
  · exact IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  · exact IsIntegral.of_pow hn (by rw [h']; exact isIntegral_one)

theorem phase_irrational {a : ℝ} (ht : ¬ IsIntegral ℤ (phase a + phase (-a))) :
    Irrational (a / (2*π)) := by
  apply (irrational_iff_ne_rational _).mpr
  intro m b hb h
  have e := (div_eq_div_iff (show 2*π ≠ 0 by positivity)
    (show (b : ℝ) ≠ 0 by exact_mod_cast hb)).mp h
  have pos : ∃ n : ℕ, 0 < n ∧ (b = (n : ℤ) ∨ b = -(n : ℤ)) := by
    by_cases s : 0 < b
    · exact ⟨b.toNat,by omega,Or.inl (by omega)⟩
    · exact ⟨(-b).toNat,by omega,Or.inr (by omega)⟩
  obtain ⟨n,hn,hb'⟩ := pos
  apply ht
  apply sum_integral hn
  rcases hb' with eb | eb
  · rw [eb,Int.cast_natCast] at e
    exact period_power (m := m) (by linarith only [e])
  · rw [eb,Int.cast_neg,Int.cast_natCast] at e
    exact period_power (m := -m) (by rw [Int.cast_neg]; linarith only [e])

theorem phase_data (t : ℝ) (low : -2 ≤ t) (high : t ≤ 2)
    (nt : ¬ IsIntegral ℤ (t : ℂ)) :
    ∃ a : ℝ, Irrational (a / (2*π)) ∧ phase a + phase (-a) = (t : ℂ) ∧
      phase a ≠ phase (-a) := by
  let a := Real.arccos (t/2)
  have eq : phase a + phase (-a) = (t : ℂ) := by
    rw [phase_pair, show Real.cos a = t/2 from Real.cos_arccos (by linarith) (by linarith),
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have no : ¬ IsIntegral ℤ (phase a + phase (-a)) := by rw [eq]; exact nt
  refine ⟨a,phase_irrational no,eq,?_⟩
  intro e
  exact no (sum_integral (n := 2) (by decide)
    (by rw [pow_two]; exact (congrArg (fun z => phase a*z) e).trans (phase_inverse a)))

end BHP9.Packing
end
