module

public import RFT31Mod60Statement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Keep the signed height and the colour difference in twelfths.
The colour argument to Digits already uses sixths. -/
structure Step where
  /-- Doubled colour difference of the step. -/
  tone : ℤ
  /-- Signed height difference of the step. -/
  rise : ℤ

/-- Doubled colour change and height change across a lag. -/
abbrev edge (X : Digits) (b : Bool) (d j : Time) : Step :=
  ⟨2 * ((X.color b (j+d) : ℤ) - (X.color b j : ℤ)),X.height b (j+d) - X.height b j⟩

/-- Starting position of a lag edge after the frame change. -/
abbrev anchor (m : Move60) (b : Bool) (d j : Time) : Time :=
  let s := m.frame.shift b
  let r : Time := m.frame.time
  if m.frame.rev b then s - r * (j+d) else s + r * j

/-- Signed height relation and colour congruence modulo twelve under a shear. -/
abbrev shear (a : ℤ) (e : Bool) (x y : Step) : Prop :=
  y.rise = (if e then -x.rise else x.rise) ∧
    (12 : ℤ) ∣ y.tone - x.tone - a * x.rise

/-- Class of a step by stationary colour or absolute height change. -/
abbrev hue (x : Step) : ℤ :=
  if x.rise = 0 then (x.tone % 12) % 3 else 2 + |x.rise|

/-- Alternating product of two steps scaled by the first rise and reduced modulo three. -/
abbrev wedge (x y : Step) : ℤ :=
  ((((x.tone % 12) * y.rise - (y.tone % 12) * x.rise) % 12) * x.rise % 12) % 3

/-- Code combining the second hue and the two ordered alternating products. -/
abbrev arm (x y : Step) : ℤ := 9 * hue y + 3 * wedge x y + wedge y x

/-- Code of a middle step and its two neighbours with their order forgotten. -/
abbrev mark (x y z : Step) : ℤ :=
  2025 * hue y + 45 * min (arm y x) (arm y z) + max (arm y x) (arm y z)

/-- Local symbol formed from three consecutive lag edges. -/
abbrev symbol (X : Digits) (b : Bool) (d j : Time) : ℤ :=
  mark (edge X b d (j-d)) (edge X b d j) (edge X b d (j+d))

/-- One time unit and one swap, shared across every input lag. Each
permutation is on the 26 original time labels, retaining multiplicity. -/
@[expose] def sameSignatures (X Y : Digits) : Prop :=
  ∃ (r : Timeˣ) (s : Bool), ∀ (d : Timeˣ) (b : Bool), ∃ f : Time ≃ Time,
    ∀ j, symbol Y b d j = symbol X (toggle s b) (r * d : Timeˣ) (f j)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey
