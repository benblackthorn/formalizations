module

public import BHP6DitaQForce

import BHP6DitaQIntegral
import BHP6DitaReal

public section

noncomputable section

namespace BHP6.Dita.Torsion
open Complex
open Rational (Gaussian)
open scoped ComplexConjugate

/-- A positive integral power of the phase is one. -/
@[expose] def finiteOrder (c : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ c^n = 1

theorem twice_integral {z : ℂ} (hu : z * conj z = 1) (ht : finiteOrder z)
    (q : ℚ) (hq : z.re = (q : ℝ)) : ∃ r : ℤ, (r : ℝ) = 2*z.re := by
  obtain ⟨n,hn,hz⟩ := ht
  have e : z + conj z = ((2*q : ℚ) : ℂ) := by
    calc
      _ = ((2*z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
      _ = _ := by rw [hq]; norm_cast
  obtain ⟨r,hr⟩ := integer_trace hu (2*q) e n hn hz
  refine ⟨r, ?_⟩
  simpa [two_mul] using congrArg Complex.re hr

theorem turn {z : ℂ} (hu : z * conj z = 1) (ht : finiteOrder z) :
    (-I*z) * conj (-I*z) = 1 ∧ finiteOrder (-I*z) := by
  constructor
  · calc
      _ = (-I) * (conj (-I)) * (z * conj z) := by rw [map_mul]; ring
      _ = 1 := by
        rw [hu, map_neg, conj_I, neg_neg, neg_mul, ← pow_two, I_sq, neg_neg, one_mul]
  · obtain ⟨n,hn,hz⟩ := ht
    have hi : (-I)^4 = 1 := by
      rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, neg_sq, I_sq]
      norm_num
    refine ⟨n*4, by omega, ?_⟩
    rw [mul_pow, pow_mul z n 4, hz, one_pow, mul_one, Nat.mul_comm n 4,
      pow_mul, hi, one_pow]

theorem short_coord {a b : ℤ} (h : a^2 + b^2 = 4) (ne : b ≠ 0) : a^2 ≤ 1 := by
  have ha : a^2 < 4 := by linarith [sq_pos_of_ne_zero ne]
  have lo : -2 < a := by nlinarith [sq_nonneg (a+2)]
  have hi : a < 2 := by nlinarith [sq_nonneg (a-2)]
  have narrow : -1 ≤ a ∧ a ≤ 1 := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr narrow.2) (sub_nonneg.mpr narrow.1)]

theorem integer_axes {a b : ℤ} (h : a^2 + b^2 = 4) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : b = 0
  · exact Or.inr hb
  have h' : b^2 + a^2 = 4 := (add_comm _ _).trans h
  exfalso
  linarith [short_coord h hb, short_coord h' ha]

theorem axis {c : ℂ} (hc : ‖c‖ = 1) (ht : finiteOrder c) (hg : Gaussian c) :
    c.re = 0 ∨ c.im = 0 := by
  obtain ⟨g,h,eg,eh⟩ := hg
  have unit := norm_unit hc
  obtain ⟨r,hr⟩ := twice_integral unit ht g eg
  obtain ⟨tu,tt⟩ := turn unit ht
  have imag : (-I*c).re = c.im := by simp [Complex.mul_re]
  obtain ⟨s,hs⟩ := twice_integral tu tt h (imag.trans eh)
  rw [imag] at hs
  have equation : c.re^2 + c.im^2 = 1 := by
    simpa [Complex.mul_re, pow_two] using congrArg Complex.re unit
  have e : (r : ℝ)^2 + (s : ℝ)^2 = 4 := by
    rw [hr,hs]
    linear_combination 4 * equation
  have e' : r^2 + s^2 = 4 := by exact_mod_cast e
  rcases integer_axes e' with rfl | rfl
  · left; norm_num at hr; linarith
  · right; norm_num at hs; linarith

end BHP6.Dita.Torsion
