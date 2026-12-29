module

public import BHDisplayNumerals
public import Mathlib.Data.ZMod.Basic

/-! The shared ordered six-by-six exponent display for Propositions 7 and 8. -/

public section

open scoped Butson.DisplayNumerals

namespace BHP7Quadratic

/-- Six exponents modulo eight in the column order of equation (1). -/
@[expose] def line (a b c d e f : ZMod 8) (j : Fin 6) : ZMod 8 :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

end BHP7Quadratic

namespace BHPrintedPair.P8

/-- An exponent row of the order-six seed, indexed from zero. -/
@[expose] def digitRow (a b c d e f : ZMod 8) (j : Fin 6) : ZMod 8 :=
  BHP7Quadratic.line a b c d e f j

/-- The six exponent rows of equation (1) in their displayed order. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := fun i =>
  match i.val with
  | 0 => digitRow 0 0 0 0 0 0
  | 1 => digitRow 0 0 2 4 4 6
  | 2 => digitRow 0 2 6 1 5 4
  | 3 => digitRow 0 4 3 7 1 5
  | 4 => digitRow 0 4 7 5 3 1
  | _ => digitRow 0 6 4 3 7 2

end BHPrintedPair.P8

namespace Butson.EightGap.Spin.Digits.Six

/-- Exponents of the eighth-root seed for the exact pivot calculation. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := BHPrintedPair.P8.table

end Butson.EightGap.Spin.Digits.Six

namespace BHP7Quadratic

/-- Exponents of the eighth-root seed for the quadratic defect gap. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := Butson.EightGap.Spin.Digits.Six.table

end BHP7Quadratic

namespace BHP8Eighth

/-- Exponents of the eighth-root seed in the ordinary tensor calculation. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := BHP7Quadratic.table

end BHP8Eighth
