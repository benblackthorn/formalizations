module

public import BHP3SpectralPhi
public import BHP3GaussComplex

public section

/- One actual primitive fifth root in the ordered rectangle matrix.
No change of root or spectral simplicity assumption is used here. -/
namespace BHP3Rect.Spectrum
open BHP3Rect.Integral BHP3CRT.Cubic Polynomial

theorem at_root (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    (literal (powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1).charpoly =
      (X-1)^19 * (X+1) * (phi (X : ℂ[X]))^2 *
        (orbit ζ (g (2 : ℂ)⁻¹))^4 * (orbit ζ (s (2 : ℂ)⁻¹))^2 := by
  have hn : (powers ζ hζ.pow_eq_one).val 1 ≠ 1 := by
    rw [powers_one]
    intro he
    exact (by decide : ¬ ((5 : ℕ) ∣ 1)) (hζ.dvd_of_pow_eq_one 1 ((pow_one ζ).trans he))
  have h10 : (10 : ℂ) ≠ 0 := by
    have h : ((10 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    simpa only [Nat.cast_ofNat] using h
  have h₂ : (2 : ℂ) ≠ 0 := by
    have h : ((2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    simpa only [Nat.cast_ofNat] using h
  have hd := mul_inv_cancel₀ h10
  have hh : (5 : ℂ)*(10 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    apply mul_left_cancel₀ h₂
    rw [half hd, mul_inv_cancel₀ h₂]
  rw [unpowered_phi hn hd, powers_one, hh]

end BHP3Rect.Spectrum
