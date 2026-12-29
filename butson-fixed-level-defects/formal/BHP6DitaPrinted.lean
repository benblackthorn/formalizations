module

public import BHP6DitaQAxes

import BHP6DitaReal
import BHP6DitaQDimension

public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open BHMain.Exceptional
open Rational (Gaussian)
open Torsion (finiteOrder)
open scoped ComplexConjugate Classical

theorem fourth_of_axis {c : ℂ} (hc : ‖c‖ = 1) (ha : c.re = 0 ∨ c.im = 0) :
    c^4 = 1 := by
  have u := norm_unit hc
  rw [show (4 : ℕ) = 2*2 from rfl, pow_mul]
  rcases ha with hr | hi
  · have neg : conj c = -c := by apply Complex.ext <;> simp [hr]
    rw [neg, mul_neg] at u
    have sq : c^2 = -1 := by rw [pow_two]; linear_combination (-1 : ℂ) * u
    rw [sq]
    norm_num
  · have fix : conj c = c := by apply Complex.ext <;> simp [hi]
    rw [fix] at u
    rw [pow_two c, u, one_pow]

theorem gaussian_of_fourth {c : ℂ} (hc : c^4 = 1) : Gaussian c := by
  have z : ((c-1)*(c+1))*((c-I)*(c+I)) = 0 := by
    calc
      _ = (c^2-1)*(c^2-I^2) := by ring
      _ = c^4-1 := by rw [I_sq]; ring
      _ = 0 := by rw [hc, sub_self]
  rcases mul_eq_zero.mp z with l | r
  · rcases mul_eq_zero.mp l with l | l
    · rw [sub_eq_zero.mp l]
      exact ⟨1,0,by simp,by simp⟩
    · rw [add_eq_zero_iff_eq_neg.mp l]
      exact ⟨-1,0,by simp,by simp⟩
  · rcases mul_eq_zero.mp r with r | r
    · rw [sub_eq_zero.mp r]
      exact ⟨0,1,by simp,by simp⟩
    · rw [add_eq_zero_iff_eq_neg.mp r]
      exact ⟨0,-1,by simp,by simp⟩

theorem gaussian_iff {c : ℂ} (hc : ‖c‖ = 1) (ht : finiteOrder c) :
    Gaussian c ↔ c^4 = 1 :=
  ⟨fun hg => fourth_of_axis hc (Torsion.axis hc ht hg), gaussian_of_fourth⟩

theorem printed_rational (c : ℂ) (hc : ‖c‖ = 1)
    (ht : ∃ n : ℕ, 0 < n ∧ c^n = 1) :
    held (Rat.castHom ℂ) (board c) o o = if c^4 = 1 then 4 else 1 := by
  by_cases e : c^4 = 1
  · rw [ite_eq_left e]
    exact Rational.four hc (gaussian_of_fourth e)
  · rw [ite_eq_right e]
    exact Rational.one hc (fun h => e ((gaussian_iff hc ht).mp h))

end BHP6.Dita
