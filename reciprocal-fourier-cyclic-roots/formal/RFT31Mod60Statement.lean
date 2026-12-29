module

public import RFT31FifthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Signed phase tables. Colour digits are read modulo six; integer
heights retain their signs, and the two offsets need not agree. -/
structure Digits where
  /-- Nonnegative colour exponent on each strand and time index. -/
  color : Bool → Time → ℕ
  /-- Signed height of each letter on both strands. -/
  height : Bool → Time → ℤ
  /-- Lower endpoint of the height interval for each strand. -/
  base : Bool → ℤ

/-- A twelfth-root phase index, a reflection bit and a time frame. -/
structure Move60 where
  /-- Phase residue modulo twelve for the parameter change. -/
  phase : Fin 12
  /-- Flag for inversion of the parameter. -/
  reflect : Bool
  /-- Time frame attached to the digit move. -/
  frame : Frame

/-- Convert integer digits to root colours while retaining the heights and bases. -/
noncomputable abbrev raw (ζ : ℂ) (X : Digits) : Further.Raw :=
  ⟨fun b j => (ζ ^ 10) ^ X.color b j,X.height,X.base⟩

/-- Both height lists lie in their prescribed intervals of width two. -/
abbrev narrow (X : Digits) : Prop :=
  ∀ b, interval (X.height b) (X.base b) 2

/-- Parameter exponent after a phase shift and possible reflection. -/
abbrev shift (m : Move60) : ℤ :=
  5 * (m.phase.val : ℤ) + (if m.reflect then -12 else 12)

/-- Colour in units of ten plus the given multiple of the height. -/
abbrev digit (X : Digits) (v : ℤ) (b : Bool) (j : Time) : ℤ :=
  10 * (X.color b j : ℤ) + v * X.height b j

/-- Digit relative to time zero at parameter exponent twelve. -/
abbrev baseDigit (X : Digits) (b : Bool) (j : Time) : ℤ :=
  digit X 12 b j - digit X 12 b 0

/-- Transformed digit difference relative to the shifted origin with reversal sign. -/
abbrev movedDigit (X : Digits) (m : Move60) (b : Bool) (j : Time) : ℤ :=
  let s := m.frame.shift b
  let a := toggle m.frame.swap b
  let r : Time := m.frame.time
  let w := digit X (shift m) a
  if m.frame.rev b then w s - w (s - r*j) else w (s + r*j) - w s

/-- This test is entirely integral. Both shores use the same phase in
Fin 12, reflection bit and time unit. -/
@[expose] def accept (X Y : Digits) (m : Move60) : Bool :=
  decide (∀ (b : Bool) (j : Time), (60 : ℤ) ∣ baseDigit Y b j - movedDigit X m b j)

/-- Some move passes the modulo-sixty comparison. -/
abbrev direct (X Y : Digits) : Prop := ∃ m, accept X Y m = true

/-- Digit data of a starting pair with its colours doubled. -/
abbrev indexedStart (i : Fin 29) : Digits :=
  ⟨fun b j => 2 * Finite29.tone (Finite29.AnchorSlot.word i b) j.val,
    fun b => Finite29.height (Finite29.AnchorSlot.word i b),fun _ => -1⟩

/-- Six extra inputs, eighteen targets and the index of the distinguished target. -/
structure Inventory where
  /-- Six additional sources encoded by digits. -/
  extra : Fin 6 → Digits
  /-- Digit pair for each of the eighteen targets. -/
  target : Target → Digits
  /-- Index of the target assigned to the distinguished input. -/
  opposite : Target

/-- Convert a digit inventory into complex data using a sixtieth root. -/
noncomputable abbrev display (ζ : ℂ) (B : Inventory) : SignedData :=
  ⟨ζ^20,raw ζ ∘ B.extra,raw ζ ∘ B.target,B.opposite⟩

/-- Digit pair at a starting or extra origin. -/
abbrev input (B : Inventory) : Origin → Digits
  | .inl i => indexedStart i
  | .inr j => B.extra j

/-- Surjective matching of inputs to targets by direct moves, preserving the marked origin. -/
@[expose] def directions (B : Inventory) : Prop :=
  ∃ f : Origin → Target, Function.Surjective f ∧ f (.inl 16) = B.opposite ∧
    ∀ i, direct (input B i) (B.target (f i))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
