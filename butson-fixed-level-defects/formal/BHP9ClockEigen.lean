module

public import BHP9ClockGrid

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The actual normalized rectangle translates the partially transformed
   row variable by +u⁻¹ m, so a positive mode acquires +α β u⁻¹. -/
noncomputable section
namespace BHP9.Clock.Grid
open Butson.SheetMeasure.Partial renaming Sites → Site
open Butson.FourierLetter (tone tone_add)
open Butson.SheetMeasure (rectangle)
open Butson.SheetMeasure.Partial

variable {q : ℕ} [NeZero q] {η : ℂ}

/-- Phase gained by a Fourier mode with exponent equal to its coordinate product times `u⁻¹`. -/
@[expose] def gain (η : ℂ) (u : (ZMod q)ˣ) (z : Site q) : ℂ :=
  tone η (z.1 * z.2 * ((u⁻¹ : (ZMod q)ˣ) : ZMod q))

/-- Character along the row coordinate supported at a single frequency in the second coordinate. -/
private def spike (η : ℂ) (z : Site q) (a m : ZMod q) : ℂ :=
  if m = z.2 then tone η (1 * a * z.1) else 0

private theorem column (η : ℂ) (z : Site q) :
    packed (synth η (spike η z)) = fun x => square (forward q η) x z := by
  funext x
  change (∑ m, tone η (1 * x.2 * m) *
    (if m = z.2 then tone η (1 * x.1 * z.1) else 0)) =
    tone η (1 * x.1 * z.1) * tone η (1 * x.2 * z.2)
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_comm _ _

private theorem move_spike (hz : IsPrimitiveRoot η q) (u : (ZMod q)ˣ) (z : Site q) :
    shift ((u⁻¹ : (ZMod q)ˣ) : ZMod q) (spike η z) =
      fun a m => spike η z a m * gain η u z := by
  funext a m
  by_cases hm : m = z.2
  · subst m
    simp only [shift, spike, ite_true, gain, ← tone_add hz]
    congr 1
    ring
  · simp only [shift, spike, ite_eq_right hm, zero_mul]

private theorem scaled (η : ℂ) (w : ZMod q → ZMod q → ℂ) (b : ℂ) :
    packed (synth η (fun a m => w a m * b)) =
      fun x => packed (synth η w) x * b := by
  funext x
  change (∑ m, tone η (1 * x.2 * m) * (w x.1 m * b)) =
    (∑ m, tone η (1 * x.2 * m) * w x.1 m) * b
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem eigen (hz : IsPrimitiveRoot η q) (hq : (q : ℂ) ≠ 0) (u : (ZMod q)ˣ)
    (c z : Site q) :
    (rectangle (raw η u) * square (forward q η)) c z =
      square (forward q η) c z * gain η u z := by
  have eq := moved hz hq u (spike η z)
  simp only [move_spike hz, scaled, column] at eq
  exact congrFun eq c

end BHP9.Clock.Grid
end
