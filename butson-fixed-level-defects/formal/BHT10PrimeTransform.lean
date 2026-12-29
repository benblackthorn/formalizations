module

public import BHT10PrimeMark

public section

/- Fourier inversion with the normalization used by the physical mixed row. -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Fourier

variable {p : ℕ} [Fact p.Prime]

/-- Unnormalized Fourier transform with the positive prime-order character. -/
@[expose] def ft (f : ZMod p → ℂ) (d : ZMod p) : ℂ := ∑ a : ZMod p, mark (a * d) * f a

/-- Inverse Fourier transform with the negative character and factor `1/p`. -/
@[expose] def back (f : ZMod p → ℂ) (a : ZMod p) : ℂ := (p : ℂ)⁻¹ * ft f (-a)

theorem ft_twice (f : ZMod p → ℂ) (k : ZMod p) :
    ft (ft f) k = (p : ℂ) * f (-k) := by
  simp only [ft, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ x : ZMod p, (∑ y : ZMod p, mark (y * (x + k))) * f x
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [← mul_assoc, ← mark_add, show y * k + x * y = y * (x + k) by ring]
  rw [Finset.sum_eq_single (-k)]
  · rw [ortho, neg_add_cancel, ite_eq_left rfl]
  · intro x _ hx
    have hn : x + k ≠ 0 := by
      intro e
      exact hx (by rw [← add_sub_cancel_right x k, e, zero_sub])
    rw [ortho, ite_eq_right hn, zero_mul]
  · simp

theorem ft_smul (c : ℂ) (f : ZMod p → ℂ) (k : ZMod p) :
    ft (fun a => c * f a) k = c * ft f k := by
  unfold ft
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem ft_reflect (f : ZMod p → ℂ) (k : ZMod p) :
    ft (fun a => f (-a)) k = ft f (-k) := by
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg }
  have h := Equiv.sum_comp e (fun x => mark (x * (-k)) * f x)
  change (∑ x : ZMod p, mark ((-x) * (-k)) * f (-x)) = ft f (-k) at h
  simpa only [ft, neg_mul_neg] using h

theorem ft_conj (f : ZMod p → ℂ) (k : ZMod p) :
    conj (ft f k) = ft (fun x => conj (f x)) (-k) := by
  simp only [ft, map_sum, map_mul, mark_conj, mul_neg]

theorem back_ft (f : ZMod p → ℂ) (x : ZMod p) : back (ft f) x = f x := by
  rw [back, ft_twice, neg_neg, ← mul_assoc, inv_mul_cancel₀ (denom p), one_mul]

theorem ft_back (f : ZMod p → ℂ) (x : ZMod p) : ft (back f) x = f x := by
  change ft (fun a => (p : ℂ)⁻¹ * ft f (-a)) x = f x
  rw [ft_smul (p : ℂ)⁻¹ (fun a => ft f (-a)), ft_reflect (ft f), ft_twice,
    neg_neg, ← mul_assoc,
    inv_mul_cancel₀ (denom p), one_mul]

theorem ft_injective : Function.Injective (ft (p := p)) := by
  intro f g h
  funext x
  exact (back_ft f x).symm.trans ((congrArg (fun y => back y x) h).trans (back_ft g x))

/-- Fourier transform of a real residue function interpreted over the complex numbers. -/
@[expose] def wave (f : ZMod p → ℝ) : ZMod p → ℂ := ft (fun a => (f a : ℂ))

/-- Real part of an inverse Fourier transform, used to recover a real column. -/
def profile (g : ZMod p → ℂ) (a : ZMod p) : ℝ := (back g a).re

theorem wave_neg (f : ZMod p → ℝ) (k : ZMod p) :
    wave f (-k) = conj (wave f k) := by
  simp only [wave, ft_conj, Complex.conj_ofReal]

theorem profile_wave (f : ZMod p → ℝ) : profile (wave f) = f := by
  funext a
  simp only [profile, wave, back_ft, Complex.ofReal_re]

theorem wave_profile (g : ZMod p → ℂ) (h : ∀ d, g (-d) = conj (g d)) :
    wave (profile g) = g := by
  have h' : (fun a => conj (g a)) = fun a => g (-a) := funext fun a => (h a).symm
  have c : (fun a => ((profile g a : ℝ) : ℂ)) = back g := by
    funext a
    have hr : conj (back g a) = back g a := by
      rw [back, map_mul, map_inv₀, map_natCast, ft_conj, h', ft_reflect, neg_neg]
    rw [profile, Complex.re_eq_add_conj, hr]
    ring
  rw [wave, c]
  exact funext (ft_back g)

end BHT10.Fourier
