module

public import ConductorDescent.Interval.Peak.Readings

/-!
# Fourier coefficients of a pointwise square
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

namespace Full

namespace Dual

variable {A : Type u} [AddCommGroup A] [Fintype A]

/-- Fourier coefficient of a real function on a finite abelian group. -/
@[expose]
noncomputable def coeff (f : A → ℝ) (χ : AddChar A ℂ) : ℂ :=
  read (fun t => f t) χ / (Fintype.card A:ℂ)

theorem recover (f : A → ℝ) (t : A) :
    ∑ χ : AddChar A ℂ, coeff f χ * χ (-t) = f t := by
  have pos : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coeff,div_mul_eq_mul_div,← sum_div,inversion]
  exact mul_div_cancel_left₀ _ pos

theorem total (f : A → ℝ) : ∑ χ, coeff f χ = f 0 := by
  simpa using recover f 0

theorem zero (f : A → ℝ) :
    coeff f 0 = (↑(∑ t, f t) : ℂ) / (Fintype.card A:ℂ) := by
  simp [coeff,read]

theorem opp (f : A → ℝ) (χ : AddChar A ℂ) :
    coeff f (-χ) = star (coeff f χ) := by
  simp [coeff,read,AddChar.map_neg_eq_conj]

theorem square (f : A → ℝ) (χ : AddChar A ℂ) :
    ∑ ψ, coeff f ψ * coeff f (χ - ψ) = coeff (fun t => f t ^ 2) χ := by
  have factor (ψ : AddChar A ℂ) (t : A) :
      coeff f ψ * ((χ - ψ) t * f t) = (χ t * f t) * (coeff f ψ * ψ (-t)) := by
    rw [AddChar.sub_apply]
    ring
  conv_lhs =>
    arg 2
    ext ψ
    arg 2
    rw [coeff,read]
  simp only [← mul_div_assoc,← sum_div,mul_sum,factor]
  rw [sum_comm]
  simp only [← mul_sum,recover]
  simp only [coeff,read,sq,Complex.ofReal_mul,mul_assoc]

theorem energy {f : A → ℝ} (sign : ∀ t, f t ^ 2 = 1) :
    ∑ χ, ‖coeff f χ‖ ^ 2 = 1 := by
  have s := square f 0
  simp only [zero_sub,opp,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,zero,sign,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Complex.ofReal_natCast,div_self (by exact_mod_cast Fintype.card_ne_zero :
      (Fintype.card A:ℂ) ≠ 0)] at s
  exact_mod_cast s

theorem vanish {f : A → ℝ} (sign : ∀ t, f t ^ 2 = 1)
    {χ : AddChar A ℂ} (ne : χ ≠ 0) :
    ∑ ψ, coeff f ψ * coeff f (χ-ψ) = 0 := by
  rw [square,coeff,read]
  simp [sign,AddChar.sum_eq_zero_iff_ne_zero.mpr ne]

theorem ripple (f : A → ℝ) {χ : AddChar A ℂ} (ne : χ ≠ 0) :
    (Fintype.card A:ℝ) * ‖∑ ψ, coeff f ψ * coeff f (χ-ψ)‖ ≤ ∑ t, |f t ^ 2 - 1| := by
  have eq : read (fun t => (↑(f t ^ 2):ℂ)) χ =
      ∑ t, χ t * (↑(f t ^ 2 - 1:ℝ):ℂ) := by
    simp only [read,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one,
      sum_sub_distrib,AddChar.sum_eq_zero_iff_ne_zero.mpr ne,sub_zero]
  have n : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [square,coeff,eq,norm_div,Complex.norm_natCast,mul_div_cancel₀ _ n]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs,le_refl]

end Dual

end Full

end ConductorDescent.Interval.Peak
