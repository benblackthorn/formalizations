module

public import BHP6DitaBoard

import BHP6DitaSolution

public section

noncomputable section

namespace BHP6.Dita.Control
open Complex Site
open BHMain.Exceptional
open scoped ComplexConjugate

theorem norm_of_unit {z : ℂ} (u : z * conj z = 1) : ‖z‖ = 1 := by
  have sq : ((‖z‖ : ℝ) : ℂ)^2 = 1 := by
    calc
      _ = z * conj z := by simpa only [ofReal_pow] using (Complex.mul_conj' z).symm
      _ = 1 := u
  rw [← ofReal_pow] at sq
  have e : ‖z‖^2 = 1 := Complex.ofReal_injective (sq.trans Complex.ofReal_one.symm)
  nlinarith [norm_nonneg z]

theorem lower_order : (1 : ℂ)^2 = 1 ∧
    held ofRealHom (board 1) o o = 4 ∧ held (Rat.castHom ℂ) (board 1) o o = 4 := by
  obtain ⟨real,rational⟩ := physical_defects 1 norm_one
  rw [same_dimension ofRealHom] at real
  have rat := rational 1 (by decide) (one_pow 1)
  rw [same_dimension (Rat.castHom ℂ)] at rat
  exact ⟨one_pow _, real, by simpa using rat⟩

/-- Primitive cube root of unity with positive imaginary part. -/
def cube : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

theorem cube_order : ‖cube‖ = 1 ∧ cube^3 = 1 ∧ cube^4 ≠ 1 ∧
    held ofRealHom (board cube) o o = 4 ∧ held (Rat.castHom ℂ) (board cube) o o = 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have u : cube * conj cube = 1 := by
    apply Complex.ext
    · simp [cube, Complex.mul_re]; nlinarith [h]
    · simp [cube, Complex.mul_im]; ring
  have eq : cube^2 + cube + 1 = 0 := by
    apply Complex.ext
    · simp [cube, pow_two, Complex.mul_re]; nlinarith [h]
    · simp [cube, pow_two, Complex.mul_im]; ring
  have three : cube^3 = 1 := by linear_combination (cube - 1) * eq
  have bad : cube^4 ≠ 1 := by
    intro e
    rw [show (4 : ℕ) = 3+1 from rfl, pow_succ, three, one_mul] at e
    have f := congrArg Complex.re e
    norm_num [cube] at f
  have unit := norm_of_unit u
  have real := (physical_defects cube unit).1
  rw [same_dimension ofRealHom] at real
  have rat := (BHP6.Dita.solution cube unit).2 ⟨3, by decide, three⟩
  rw [same_dimension (Rat.castHom ℂ)] at rat
  exact ⟨unit, three, bad, real, by simpa only [ite_eq_right bad] using rat⟩

end BHP6.Dita.Control
