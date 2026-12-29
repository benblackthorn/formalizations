module

public import BHP3BucketTests

public section

/- The rational amplitudes are fixed; the cyclotomic rotation
acts on the single coefficient of the ordered row equation. -/
namespace BHP3Rect.Stack
open BHP3CRT.Cubic.Quintic Paired

variable {I : Type} [Fintype I]

/-- Rational row sum evaluated at a chosen power of the primitive fifth root. -/
noncomputable def orbitRow (s : I → F) (x : I → ℚ) (u : F) : Q5 :=
  ∑ j : I, (Integral.powers z primitive.pow_eq_one).val (u * s j) * (x j : Q5)

theorem double_row (s : I → F) (x : I → ℚ) (u : F) :
    rotation (orbitRow s x u) = orbitRow s x (2*u) := by
  rw [orbitRow,map_sum,orbitRow]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_ratCast,mul_assoc (2 : F),two_mul,
    (Integral.powers z primitive.pow_eq_one).add]
  change rotation (z ^ (u * s j).val) * (x j : Q5) =
    (z ^ (u * s j).val * z ^ (u * s j).val) * (x j : Q5)
  rw [map_pow,rotates,pow_two,mul_pow]

theorem read_orbit (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (η : Q5 →+* ℂ) (he : η z = ζ) (s : I → F) (x : I → ℚ) (u : F) :
    η (orbitRow s x u) = signal (phase ζ hζ) s (fun j => Rat.castHom ℂ (x j)) u := by
  rw [orbitRow,map_sum,signal]
  apply Finset.sum_congr rfl
  intro j _
  change η (z ^ (u*s j).val * (x j : Q5)) = ζ ^ (u*s j).val * (x j : ℂ)
  rw [map_mul,map_pow,he,map_ratCast]

theorem orbit_zero (s : I → F) (x : I → ℚ) (h : orbitRow s x 1 = 0)
    {u : F} (hu : u ≠ 0) : orbitRow s x u = 0 := by
  have nextSlot (v : F) (hv : orbitRow s x v = 0) : orbitRow s x (2*v) = 0 := by
    rw [← double_row,hv,map_zero]
  have orbit : ∀ a : F, a ≠ 0 →
      a = 1 ∨ a = 2*1 ∨ a = 2*(2*1) ∨ a = 2*(2*(2*1)) := by decide
  rcases orbit u hu with e|e|e|e
  · rw [e,h]
  · rw [e]
    exact nextSlot _ h
  · rw [e]
    exact nextSlot _ (nextSlot _ h)
  · rw [e]
    exact nextSlot _ (nextSlot _ (nextSlot _ h))

end BHP3Rect.Stack
