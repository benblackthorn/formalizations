module

public import ConductorDescent.Interval.NineteenSymmetry
import Mathlib.Tactic.FinCases

/-!
# The signed off-diagonal profile

The two exceptional symmetric histograms differ from the
uniform histogram by opposite multiples of the same five
integers. The sign is unchanged under reversing time.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

/-- Positive and negative signs record the two nonuniform profiles. -/
@[expose]
def sign (e f : G → Fin 5) (t : G) : ℤ :=
  if tally e f t 1 = 15 then 1 else if tally e f t 1 = 1 then -1 else 0

/-- The common properties of the signed off-diagonal entries. -/
structure Signed (Y : G → ℤ) : Prop where
  size : Fintype.card G = 19
  zero : Y 1 = 0
  values : ∀ t, Y t = 0 ∨ Y t = 1 ∨ Y t = -1
  symmetric : ∀ t, Y t⁻¹ = Y t
  sum : ∑ t, Y t = 0

theorem at_zero (e f : G → Fin 5) (d : Fin 5) :
    tally e f 1 d = if d = 0 then 2 * Fintype.card G else 0 := by
  simp [tally,digitCount,differenceWord,eq_comm (a := d),two_mul]
  split <;> simp

theorem sign_zero (e f : G → Fin 5) : sign e f 1 = 0 := by
  simp [sign,at_zero]

theorem sign_values (e f : G → Fin 5) (t : G) :
    sign e f t = 0 ∨ sign e f t = 1 ∨ sign e f t = -1 := by
  unfold sign
  split_ifs <;> simp

namespace Histograms

variable (h : Histograms e f)
include h

theorem recorded (ne : t ≠ 1) :
    (tally e f t 1 : ℤ) = 8 + 7 * sign e f t ∧
    (tally e f t 2 : ℤ) = 8 - 7 * sign e f t ∧
    (tally e f t 3 : ℤ) = 8 - 7 * sign e f t ∧
    (tally e f t 4 : ℤ) = 8 + 7 * sign e f t := by
  have cases := h.even ne
  unfold EvenBins Bins at cases
  unfold sign
  split_ifs <;> omega

theorem symmetric (t : G) : sign e f t⁻¹ = sign e f t := by
  by_cases ne : t = 1
  · simp [ne]
  have a := (h.recorded (inv_ne_one.mpr ne)).1
  have b := (h.recorded ne).2.2.2
  have eq := reverse_tally e f t 4
  rw [show -(4 : Fin 5) = 1 from rfl] at eq
  omega

theorem flat (none : ∀ t, sign e f t = 0) (ne : t ≠ 1) (d : Fin 5) :
    tally e f t d + (if d = 0 then 2 else 0) = 8 := by
  have data := h.recorded ne
  rw [none] at data
  have := h.zero t ne
  fin_cases d <;> norm_num <;> omega

end Histograms

end ConductorDescent.Interval.Nineteen
