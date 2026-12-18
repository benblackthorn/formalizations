module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Fourier readings on a finite abelian group
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

namespace Full

namespace Dual

variable {A : Type u} [AddCommGroup A] [Fintype A]

/-- Unnormalized transform with the positive sign. -/
@[expose]
noncomputable def read (f : A → ℂ) (χ : AddChar A ℂ) : ℂ :=
  ∑ x, χ x * f x

theorem inversion (f : A → ℂ) (t : A) :
    ∑ χ : AddChar A ℂ, read f χ * χ (-t) = (Fintype.card A:ℂ) * f t := by
  unfold read
  simp only [sum_mul]
  rw [sum_comm]
  have e (x : A) (χ : AddChar A ℂ) :
      χ x * f x * χ (-t) = χ (x + -t) * f x := by
    rw [χ.map_add_eq_mul,mul_right_comm]
  simp only [e,← sum_mul,AddChar.sum_apply_eq_ite,← sub_eq_add_neg,sub_eq_zero]
  simp

theorem detect (f : A → ℂ) {x : A} (ne : f x ≠ f 0) :
    ∃ χ : AddChar A ℂ, χ ≠ 0 ∧ read f χ ≠ 0 := by
  by_contra! empty
  have s (t : A) : (Fintype.card A:ℂ) * f t = read f 0 := by
    rw [← inversion,sum_eq_single 0]
    · simp
    · exact fun χ _ nz => by rw [empty χ nz,zero_mul]
    simp
  exact ne (mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card A:ℂ) ≠ 0)
    ((s x).trans (s 0).symm))

theorem shift (f : A → ℂ) (χ : AddChar A ℂ) (d : A) :
    read (fun a => f (a + d)) χ = χ (-d) * read f χ := by
  have id := Equiv.sum_comp (Equiv.addRight d) (fun x => χ x * f x)
  unfold read
  rw [← id,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [Equiv.coe_addRight,← mul_assoc,← AddChar.map_add_eq_mul]
  rw [add_comm a d,neg_add_cancel_left]

theorem no_two (odd : Odd (Fintype.card A)) {χ : AddChar A ℂ} (ne : χ ≠ 0) :
    χ + χ ≠ 0 := by
  intro bad
  obtain ⟨m,e⟩ := odd
  have id : Fintype.card (AddChar A ℂ) • χ = 0 := card_nsmul_eq_zero
  rw [AddChar.card_eq,e,add_nsmul,mul_nsmul,two_nsmul,bad,nsmul_zero,zero_add,
    one_nsmul] at id
  exact ne id

end Dual

end Full

end ConductorDescent.Interval.Peak
