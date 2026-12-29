module

public import BHP3AllLetters

import BHP3LiteralGauge
import BHP3GaussTwist

public section

/- The gauge does not acquire any phase on raising H to a unit
power. Here d is the bit-swapping multiplier of the second printed
permutation, not the within-bit conjugation used in the square. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed Transport Paired

/-- Complex row or column parameters on the ten indices. -/
abbrev FieldRows := Axis → ℂ

/-- Array obtained by adding independent row and column parameters. -/
@[expose] noncomputable def stripes (r c : FieldRows) : Tape ℂ :=
  fun p => r p.1 + c p.2

/-- Physical Berezin matrix of the order-ten seed with exponent multiplier `u`. -/
@[expose] noncomputable def original (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (u : F) :
    Matrix Site Site ℂ := literal (phase ζ hζ) (10 : ℂ)⁻¹ u

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- The twisted operator fixes every row and column phase direction. -/
@[expose] def FixedStripe (u : F) : Prop :=
  ∀ r c : FieldRows, (original ζ hζ u).mulVec (stripes r c) = stripes r c

theorem fixed_first : FixedStripe ζ hζ 1 := by
  intro r c
  change (literal (phase ζ hζ) (10 : ℂ)⁻¹ 1).mulVec
    ((fun p : Site => r p.1) + (fun p : Site => c p.2)) = _
  rw [Matrix.mulVec_add]
  exact congrArg₂ (fun f g : Tape ℂ => f+g)
    (Butson.SheetMeasure.literal_fixes_rows ζ hζ r)
    (Butson.SheetMeasure.literal_fixes_columns ζ hζ c)

theorem fixed_double {u : F} (hu : FixedStripe ζ hζ u) :
    FixedStripe ζ hζ (2*u) := by
  intro r c
  have hd : Twists d 2 := d_rect
  let f := stripes (r ∘ multiplier.symm) (c ∘ multiplier.symm)
  have he : pull d f = stripes r c := by
    funext p
    change r (multiplier.symm (multiplier p.1)) + c (multiplier.symm (multiplier p.2)) =
      r p.1 + c p.2
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h := hd.letter (phase ζ hζ) (10 : ℂ)⁻¹ u f
  have hs : (literal (phase ζ hζ) (10 : ℂ)⁻¹ u).mulVec f = f := hu _ _
  rw [hs,he] at h
  exact h.symm

theorem fixed_unit {u : F} (hu : u ≠ 0) : FixedStripe ζ hζ u := by
  have s : ∀ a : F, a ≠ 0 → a = 1 ∨ a = 2*1 ∨ a = 2*(2*1) ∨ a = 2*(2*(2*1)) := by
    decide
  have a := fixed_first ζ hζ
  have b := fixed_double ζ hζ a
  have c := fixed_double ζ hζ b
  rcases s u hu with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact fixed_double ζ hζ c

end BHP3Rect.Full
