module

public import BHP3DiagonalSimple

public section

/- The trivial character is not simple. Its actual sign pattern
admits a Walsh basis: the double-odd line is the lone negative one. -/
namespace BHP3Rect.Spectrum.Listed
open Gauss

/-- The central block has three unit eigenvalues and one negative unit eigenvalue. -/
@[expose] def central (i : Bits) : Point := .inl (.inl (i.1 && i.2))

/-- Walsh matrix on two bits with entries of magnitude `|h|`. -/
noncomputable def walsh (h : ℂ) : Matrix Bits Bits ℂ :=
  Matrix.of fun i j => if (i.1 && j.1) = (i.2 && j.2) then h else -h

private theorem square {h : ℂ} (hh : 2*h = 1) : walsh h * walsh h = 1 := by
  have hs : 4*h^2 = 1 := by linear_combination (2*h+1) * hh
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_apply, bits_sum, Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [walsh] <;>
    linear_combination hs

private theorem at_zero {χ : Phase ℂ} (hn : χ.val 1 ≠ 1) (b : ℂ) (i j : Bits) :
    block χ b 1 0 i j = if opposite i j then -(5*b) else 5*b := by
  have he : exponent 0 i j = 0 := by
    have hp (x : Plane) : pairing 0 x = 0 := by
      change (0 : F)*x.1 + 0*x.2 = 0
      rw [zero_mul, zero_mul, zero_add]
    simp [exponent, hp]
  change b * gaussian χ 1 0 i j = _
  rw [evaluate χ hn (by decide : (1 : F)*1 = 1), he, mul_zero, χ.zero]
  cases opposite i j <;> simp <;> ring1

theorem central_display {χ : Phase ℂ} {b : ℂ} (hn : χ.val 1 ≠ 1) (hb : 10*b = 1)
    (z : ℂ) (r w : Fin 3 → ℂ) :
    Display (block χ b 1 0) (fun i => value z r w (central i)) := by
  have hh := half hb
  refine ⟨walsh (5*b),walsh (5*b),square hh,square hh,?_⟩
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_diagonal,Matrix.mul_apply,bits_sum]
  simp only [at_zero hn]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [walsh, opposite, value, central, stable] <;>
    first | linear_combination (5*b)*hh | linear_combination -(5*b)*hh

end BHP3Rect.Spectrum.Listed
