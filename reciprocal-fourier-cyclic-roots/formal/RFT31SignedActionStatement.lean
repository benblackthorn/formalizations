module

public import RFT31Mod60Statement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Families are read only at unit parameters, with their two genuine origins. -/
@[expose] def clean (F : Presentation) : Prop :=
  ∀ t : ℂ, ‖t‖ = 1 → ∀ b, F t b 0 = 1 ∧ ∀ j, F t b j ≠ 0

/-- Agreement of two presentations under a single turn and frame. -/
@[expose] def related (F G : Presentation) : Prop :=
  ∃ p g, fixed F G p g

/-- Toggle a bit when the second bit is set. -/
abbrev bit (e f : Bool) := if f then !e else e
/-- Time position after scaling, optional reversal and translation. -/
abbrev pos (r : Timeˣ) (s : Time) (e : Bool) (j : Time) :=
  if e then s - (r : Time)*j else s + (r : Time)*j
/-- Offset of the inverse affine time map. -/
abbrev undoShift (r : Timeˣ) (s : Time) (e : Bool) :=
  if e then (↑(r⁻¹) : Time)*s else -((↑(r⁻¹) : Time)*s)
/-- Ratio with the order of the two arguments optionally reversed. -/
noncomputable abbrev ratio (e : Bool) (x y : ℂ) := if e then y / x else x / y

/-- Frame with unit time multiplier, zero shifts and no reversals or swap. -/
abbrev plainFrame : Frame := ⟨1,false,fun _ => false,fun _ => 0⟩
/-- Parameter turn with no scaling or reflection. -/
noncomputable abbrev plainTurn : Turn := ⟨1,one_pow _,false⟩

/-- The outer frame k selects which inner frame data g to read. -/
abbrev compose (g k : Frame) : Frame :=
  ⟨g.time*k.time,bit g.swap k.swap,fun b => bit (g.rev (toggle k.swap b)) (k.rev b),
    fun b => pos g.time (g.shift (toggle k.swap b)) (g.rev (toggle k.swap b)) (k.shift b)⟩

/-- Frame undoing the time transformation and optional swap. -/
abbrev inverse (g : Frame) : Frame :=
  ⟨g.time⁻¹,g.swap,fun b => g.rev (toggle g.swap b),
    fun b => undoShift g.time (g.shift (toggle g.swap b)) (g.rev (toggle g.swap b))⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
