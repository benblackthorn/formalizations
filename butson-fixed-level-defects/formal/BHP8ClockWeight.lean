module

public import BHP8WordProduct
public import BHC5ClockPower

import BHC5ClockTrace

public section

/- Entries carry the forward unit. Only the isolated Fourier clock
   becomes a power indexed by its inverse in the full residue ring. -/
noncomputable section

namespace Butson.EightMoment
open Butson.SheetMeasure
open Butson.SheetMeasure.Partial (T raw kernel_entry clock_power raw_trace)

variable {q : ℕ} [NeZero q]

/-- Sum of the least representatives of the inverse unit exponents along a word. -/
@[expose] def ticks : List (ZMod q)ˣ → ℕ
  | [] => 0
  | u :: us => (↑(u⁻¹) : ZMod q).val + ticks us

theorem dial_power (u : (ZMod q)ˣ) :
    dial u = T q (root q) ^ (↑(u⁻¹) : ZMod q).val := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  trans rectangle (raw (root q) u)
  · apply Matrix.ext
    rintro ⟨a,b⟩ ⟨c,d⟩
    exact (kernel_entry (primitive q) u a b c d).symm
  · exact clock_power (primitive q) hq u

theorem dial_word (us : List (ZMod q)ˣ) :
    productOf dial us = T q (root q) ^ ticks us := by
  induction us with
  | nil => rw [productOf,ticks,pow_zero]
  | cons u us ih => rw [productOf,ticks,pow_add,dial_power,ih]

theorem clock_weight (us : List (ZMod q)ˣ) :
    (productOf dial us).trace = (q : ℂ) * (Nat.gcd (ticks us) q : ℂ) := by
  rw [dial_word]
  exact raw_trace (primitive q) (Nat.cast_ne_zero.mpr (NeZero.ne q)) (ticks us)

end Butson.EightMoment
