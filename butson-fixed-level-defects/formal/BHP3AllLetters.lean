module

public import BHP3GridCarrier

public section

/- All four unit exponents use the same ordered physical frame.
There is no replacement of the row or column basis between letters. -/
namespace BHP3Rect.Paired
open Gauss Spectrum.Listed

theorem all_blocks (χ : Phase ℂ) (b : ℂ) (v : F) (z : Paint) :
    coded χ (addColor z) ∈ endSpace (letter χ b v) := by
  rw [exact_blocks]
  intro p
  have h := color_scalar z p
  simp only [boxAt,Wheel.form,h.1,h.2,zero_smul,add_zero,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem every_unit (u : F) (h : u ≠ 0) : ∃ v : F, u*v = 1 := by
  have all : ∀ a : F, a ≠ 0 → ∃ b : F, a*b = 1 := by decide
  exact all u h

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

end BHP3Rect.Paired
