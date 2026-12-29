module

public import BHP3DiagonalStamps
public import BHP3DiagonalWalsh

public section

namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Integral

/-- Spectral labels by frequency type, including the zero frequency. -/
@[expose] def frame : Tag → Bits → Point
  | .inl _ => central
  | .inr (k,.inl _) => pick (.inl false) (direct k) false
  | .inr (k,.inr _) => pick (.inr (remaining k)) (flip (direct k)) true

/-- Spectral labels at the given plane frequency in the four-coordinate basis. -/
@[expose] noncomputable def panel (ν : Plane) (i : Bits) : Point := frame (atlas.symm ν) i

variable {z : ℂ} {r w : Fin 3 → ℂ}

theorem guards (hz : IsPrimitiveRoot z 5) :
    (powers z hz.pow_eq_one).val 1 ≠ 1 ∧
    10 * (10 : ℂ)⁻¹ = 1 ∧ 5 * (10 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have h₀ : (10 : ℂ) ≠ 0 := by
    have h : ((10 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    simpa only [Nat.cast_ofNat] using h
  have he := mul_inv_cancel₀ h₀
  refine ⟨?_,he,?_⟩
  · rw [powers_one]
    intro h
    exact (by decide : ¬ ((5 : ℕ) ∣ 1)) (hz.dvd_of_pow_eq_one 1 ((pow_one z).trans h))
  · apply mul_left_cancel₀ two_ne
    rw [half he, mul_inv_cancel₀ two_ne]

theorem atlas_display (hz : IsPrimitiveRoot z 5)
    (hr : Generic z r) (hw : Generic (z^2) w) (hi : Function.Injective (value z r w))
    (a : Tag) :
    Display (block (powers z hz.pow_eq_one) (10 : ℂ)⁻¹ 1 (address a))
      (fun i => value z r w (frame a i)) := by
  obtain ⟨hn,hd,hh⟩ := guards hz
  rcases a with (_|⟨k,i|j⟩)
  · exact central_display hn hd z r w
  · have hp := generic_at hn hd k i
    rw [hh,(stamps hz.pow_eq_one k).1] at hp
    exact generic_display hz.pow_eq_one hr hw hi (direct k) hp
  · have hp := special_at hn hd k j
    obtain ⟨_,hm,hs⟩ := stamps hz.pow_eq_one k
    rw [hh,hs,hm] at hp
    exact special_display hz.pow_eq_one hr hw hi (flip (direct k)) (remaining k) hp

theorem panel_display (hz : IsPrimitiveRoot z 5)
    (hr : Generic z r) (hw : Generic (z^2) w) (hi : Function.Injective (value z r w))
    (ν : Plane) :
    Display (block (powers z hz.pow_eq_one) (10 : ℂ)⁻¹ 1 ν)
      (fun i => value z r w (panel ν i)) := by
  have h := atlas_display hz hr hw hi (atlas.symm ν)
  have e : address (atlas.symm ν) = ν := address_atlas_symm ν
  rw [e] at h
  exact h

end BHP3Rect.Spectrum.Listed
