module

public import Cyc22DigitsLabelCentralFlatQuadInstruments
public import Cyc22DigitsLabelCentralFlatQuadSevenDigits

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Unwind

variable {y : Quartet} {n i : ℕ}

/-- Subtract the normalized i-th interpolation row from a reader;
the coefficient is lifted as an integer, not a complex division. -/
@[expose] def adjust (y : Quartet) (p l : Four ℤ) (i : ℕ) : Four ℤ :=
  let c : ℤ := ((y.1^i / (i.factorial : F)).val : ℤ)
  (p.1 - c*l.1,fun j => p.2 j - c*l.2 j)

theorem adjust_read (y : Quartet) (p l : Four ℤ) (i n : ℕ) :
    measure4 y (adjust y p l i) n =
      measure4 y p n - (y.1^i / (i.factorial : F)) * measure4 y l n := by
  simp only [measure4,adjust,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val]
  ring

theorem adjust_word (p : Four ℤ) {l : Four ℤ} (h : FilterWord y l i)
    (hi : i ≤ 3) (hn : n ≤ 3) :
    measure4 y (adjust y p l i) n =
      measure4 y p n - if n = i then y.1^n else 0 := by
  rw [adjust_read,h.2 n hn]
  by_cases he : n = i
  · subst n
    simp only [ite_true,div_mul_cancel₀ _ (unit_fact (by omega : i ≤ 10))]
  rw [ite_eq_right he,ite_eq_right he,mul_zero]

/-- The zeroth interpolation slot: mass one, vanishing first,
second and third moments modulo eleven. -/
@[expose] def zeroth (y : Quartet) : Four ℤ :=
  adjust y (adjust y (adjust y (1,fun _ => 0) (instrument y 0) 1)
    (instrument y 1) 2) (instrument y 2) 3

theorem zeroth_word (hy : Separated y) (hn : n ≤ 3) :
    measure4 y (zeroth y) n = if n = 0 then (Nat.factorial 0 : F) else 0 := by
  have h₁ : FilterWord y (instrument y 0) 1 := instrument_filter hy 0
  have h₂ : FilterWord y (instrument y 1) 2 := instrument_filter hy 1
  have h₃ : FilterWord y (instrument y 2) 3 := instrument_filter hy 2
  rw [zeroth,adjust_word _ h₃ (by decide) hn,adjust_word _ h₂ (by decide) hn,
    adjust_word _ h₁ (by decide) hn]
  have he : measure4 y (1,fun _ => 0) n = y.1^n := by simp [measure4]
  rw [he]
  interval_cases n <;> simp

/-- Four interpolation columns in increasing moment order. -/
abbrev reader (y : Quartet) : Fin 4 → Four ℤ :=
  ![zeroth y,instrument y 0,instrument y 1,instrument y 2]

theorem reader_start (hy : Separated y) (j : Fin 4) (hn : n ≤ 3) :
    measure4 y (reader y j) n =
      if n = j.val then (j.val.factorial : F) else 0 := by
  fin_cases j
  · exact zeroth_word hy hn
  · exact (instrument_filter hy 0).2 n hn
  · exact (instrument_filter hy 1).2 n hn
  exact (instrument_filter hy 2).2 n hn

theorem reader_order (hy : Separated y) (j : Fin 4) (s : F) :
    OrderAtLeast (lineRow y (reader y j) s) j.val := by
  intro n hn
  have hj := j.isLt
  rw [line_jet,reader_start hy j (by omega),ite_eq_right (by omega : n ≠ j.val),zero_div,zero_mul]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
