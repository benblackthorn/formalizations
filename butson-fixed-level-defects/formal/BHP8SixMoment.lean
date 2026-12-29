module

public import BHP7Six
public import BHP8ArrayGeometry
public import BHT1LetterRanks
public import BHP3OrderedDefects
public import BHT10InversionStatement
public import Mathlib.RingTheory.RootsOfUnity.Complex

import BHT1GaugeCut
import Mathlib.Data.Fintype.BigOperators

public section

/- Keep only the ordered six-by-six input, not the rank certificates of Proposition 7.
   A power always means a tensor word of the unscaled complex matrix. -/
noncomputable section

namespace Butson.EightMoment
open Butson.EightGap.Spin.Digits (input)
open Butson.EightGap.Spin.Digits.Six (table physical)
open Butson.SheetMeasure
open Butson.TensorScale.Literal.Bridge (letters holding both)
open Butson.TensorScale.Literal.GaugeCut (gauge_in)
open Butson.LinearDephase (tangent_finrank)
open BHP3Rect.Numbered (rows defects)

export BHT10Inversion (root)

theorem primitive (n : ℕ) [NeZero n] : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The order-six eighth-root matrix evaluated at the standard primitive root. -/
@[expose] def H : Matrix (Fin 6) (Fin 6) ℂ := input table (root 8)

theorem at_entry (i j : Fin 6) :
    H i j = root 8 ^ (table i j).val := rfl

theorem at_level : ∀ i j, H i j ^ 8 = 1 := (physical (primitive 8)).eighth
theorem gram : Physical.Balanced H := (physical (primitive 8)).balanced

/-- Physical index word for a tensor power of the six-row seed. -/
abbrev Axis (r : ℕ) := BHPrintedPair.P8.Word r
export Butson.EightGap.Spin (Cell)

/-- Ordinary tensor power of the eighth-root seed without an extra Fourier factor. -/
@[expose] def bare (r : ℕ) : Matrix (Axis r) (Axis r) ℂ := Moments.tensor r H
/-- Berezin operators of the four unit twists modulo eight. -/
@[expose] def B : (ZMod 8)ˣ → Matrix Cell Cell ℂ := letters 8 H

theorem bare_gram (r : ℕ) : Physical.Balanced (bare r) :=
  Physical.balanced_tensor gram r

theorem bare_fields (r : ℕ) :
    Module.finrank ℝ (rows Complex.ofRealHom (bare r)) =
      Module.finrank ℂ (holding B {1} r) ∧
    Module.finrank ℚ (rows (Rat.castHom ℂ) (bare r)) =
      Module.finrank ℂ (holding B Set.univ r) :=
  (both (primitive 8) at_level gram r).1

theorem bare_first (r : ℕ) :
    let d := defects (bare r) (fun _ => 0)
    Module.finrank ℂ (holding B {1} r) = (2 * 6^r - 1) + d.1 ∧
    Module.finrank ℂ (holding B Set.univ r) = (2 * 6^r - 1) + d.2 := by
  have e := tangent_finrank (fun _ : Fin r => (0 : Fin 6)) _
    (gauge_in (bare_gram r) Complex.ofRealHom)
  have j := tangent_finrank (fun _ : Fin r => (0 : Fin 6)) _
    (gauge_in (bare_gram r) (Rat.castHom ℂ))
  have c : Fintype.card (Axis r) = 6^r := by
    simp only [Axis,Fintype.card_fun,Fintype.card_fin]
  rw [c] at e j
  exact ⟨(bare_fields r).1.symm.trans e.1,(bare_fields r).2.symm.trans j.1⟩

end Butson.EightMoment
