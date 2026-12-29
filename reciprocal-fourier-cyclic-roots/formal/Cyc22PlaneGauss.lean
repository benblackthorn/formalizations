module

public import Cyc22PlaneCharacter
public import Cyc22PlaneFrequency
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The actual character transform and its nonzero scalar over the complex numbers. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Integer quadratic character, embedded in the complex field. -/
@[expose] noncomputable def signWave : Signal := fun x => (tone x : ℂ)

/-- The Gauss scalar for the fixed positive primitive q. -/
@[expose] noncomputable def gauss (q : C22ProjectiveRoot) : ℂ := ft q signWave 1

theorem sign_mul (x y : F) : signWave (x * y) = signWave x * signWave y := by
  simp only [signWave, tone_mul, Int.cast_mul]

theorem sign_square {t : F} (ht : t ≠ 0) : signWave t * signWave t = 1 := by
  rcases tone_sign ht with a | a <;> simp [signWave, a]

theorem gauss_read (q : C22ProjectiveRoot) (t : F) :
    ft q signWave t = signWave t * gauss q := by
  by_cases z : t = 0
  · subst t
    rw [ft_wave]
    simp only [signWave, zero_mul, capWave_zero, mul_one, ← Int.cast_sum, tone_sum,
      Int.cast_zero, tone_zero]
  rw [gauss, ft_wave, ft_wave, Finset.mul_sum]
  apply Finset.sum_bij (fun x _ => t * x)
  · exact fun _ _ => Finset.mem_univ _
  · exact fun _ _ _ _ e => mul_left_cancel₀ z e
  · exact fun x _ => ⟨t⁻¹ * x, Finset.mem_univ _, by
      rw [← mul_assoc, mul_inv_cancel₀ z, one_mul]⟩
  · intro x _
    rw [one_mul, sign_mul]
    calc
      _ = (signWave t * signWave t) * (signWave x * capWave q (t * x)) := by
        rw [sign_square z, one_mul]
      _ = _ := by ring

theorem gauss_ne (q : C22ProjectiveRoot) : gauss q ≠ 0 := by
  intro hg
  have z : Zeros Finset.univ (ft q signWave) := by
    intro x _
    rw [gauss_read, hg, mul_zero]
  have h : signWave = 0 := prime_cut (X := Finset.univ) (fun _ _ => Finset.mem_univ _) z le_rfl
  have e : signWave 1 = 0 := congrFun h 1
  simp [signWave, tone_one] at e

theorem translate_read (q : C22ProjectiveRoot) (t y : F) :
    (∑ x : F, signWave (x - y) * capWave q (t * x)) =
      signWave t * gauss q * capWave q (t * y) := by
  rw [← gauss_read, ft_wave, Finset.sum_mul]
  apply Finset.sum_bij (fun x _ => x - y)
  · exact fun _ _ => Finset.mem_univ _
  · intro a _ b _ e
    simpa only [sub_add_cancel] using congrArg (fun w : F => w + y) e
  · exact fun x _ => ⟨x + y, Finset.mem_univ _, add_sub_cancel_right _ _⟩
  · intro x _
    rw [mul_assoc, ← capWave_add, ← mul_add, sub_add_cancel]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
