module

public import BHC5FourierLetter
public import BHC5FourierShift
public import BHC5Rectangle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod

public section

/-! The ordinary physical Fourier letter, on ordered phase coordinates.
Raising each Hadamard entry to u occurs BEFORE taking the rectangle. -/

noncomputable section
open Butson.FourierLetter
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Partial

variable {q : ℕ} [NeZero q] {ξ : ℂ}

/-- Entry of the unnormalized Fourier matrix with the chosen root. -/
@[expose] def fourier (ξ : ℂ) (a b : ZMod q) : ℂ := tone ξ (a * b)

/-- Entrywise unit power of the Fourier matrix. -/
@[expose] def raw (ξ : ℂ) (u : (ZMod q)ˣ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun a b => fourier ξ a b ^ (u : ZMod q).val

theorem tone_pow (hz : IsPrimitiveRoot ξ q) (x : ZMod q) (s : ℕ) :
    tone ξ x ^ s = tone ξ ((s : ZMod q) * x) := by
  induction s with
  | zero => simp [tone, ZMod.val_zero]
  | succ s ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, tone_add hz]

theorem tone_neg (hz : IsPrimitiveRoot ξ q) (x : ZMod q) :
    conj (tone ξ x) = tone ξ (-x) := by
  have norm : ‖tone ξ x‖ = 1 := by
    rw [tone, Complex.norm_pow, Complex.norm_eq_one_of_pow_eq_one
      hz.pow_eq_one (NeZero.ne q), one_pow]
  have unit : tone ξ x * conj (tone ξ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm, one_pow, Complex.ofReal_one]
  have nz : tone ξ x ≠ 0 := by
    intro z
    rw [z, zero_mul] at unit
    exact zero_ne_one unit
  apply mul_left_cancel₀ nz
  rw [unit, ← tone_add hz, add_neg_cancel]
  simp only [tone, ZMod.val_zero, pow_zero]

theorem raw_entry (hz : IsPrimitiveRoot ξ q) (u : (ZMod q)ˣ) (a b : ZMod q) :
    raw ξ u a b = tone ξ ((u : ZMod q) * (a * b)) := by
  rw [raw, Matrix.of_apply, fourier, tone_pow hz, ZMod.natCast_zmod_val]

theorem raw_one (hz : IsPrimitiveRoot ξ q) :
    raw ξ (1 : (ZMod q)ˣ) = Matrix.of (fourier ξ) := by
  apply Matrix.ext
  intro a b
  rw [raw_entry hz]
  change tone ξ ((1 : ZMod q) * (a * b)) = tone ξ (a * b)
  rw [one_mul]

theorem kernel_entry (hz : IsPrimitiveRoot ξ q) (u : (ZMod q)ˣ)
    (a b c d : ZMod q) :
    rectangle (raw ξ u) (a, b) (c, d) =
      (q : ℂ)⁻¹ * tone ξ ((u : ZMod q) * (a - c) * (d - b)) := by
  simp only [rectangle, Matrix.of_apply, ZMod.card, raw_entry hz, tone_neg hz,
    ← tone_add hz]
  apply congrArg (fun z => (q : ℂ)⁻¹ * tone ξ (z : ZMod q))
  ring

/-- Read a two-variable array as a vector indexed by pairs. -/
@[expose] def packed (w : ZMod q → ZMod q → ℂ) (x : ZMod q × ZMod q) : ℂ := w x.1 x.2

theorem physical (hz : IsPrimitiveRoot ξ q) (u : (ZMod q)ˣ)
    (f : ZMod q → ZMod q → ℂ) :
    (rectangle (raw ξ u)).mulVec (packed f) = packed (letter ξ u f) := by
  funext x
  rcases x with ⟨a, b⟩
  change (∑ y : ZMod q × ZMod q, rectangle (raw ξ u) (a,b) y * packed f y) =
    letter ξ u f a b
  rw [Fintype.sum_prod_type, letter]
  simp only [kernel_entry hz, packed, Finset.mul_sum, mul_assoc]

theorem moved (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0)
    (u : (ZMod q)ˣ) (w : ZMod q → ZMod q → ℂ) :
    (rectangle (raw ξ u)).mulVec (packed (synth ξ w)) =
      packed (synth ξ (shift (↑(u⁻¹) : ZMod q) w)) := by
  rw [physical hz, shifted hz hq]

end Butson.SheetMeasure.Partial
end
