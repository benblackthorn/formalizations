module

import RFT31P17Statement
public import RFT31SlotStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase

open NinthRoster NinthRoster.CyclicFibre AnchorSlot

/-- Divide each letter by the initial letter. -/
noncomputable abbrev fixedZero (x : Time → ℂ) (j : Time) := x j / x 0

/-- Normalized strand of the chosen starting pair. -/
noncomputable abbrev strand (i : Fin 29) (b : Bool) (u t : ℂ) :=
  fixedZero (member i b u t)

/-- Reciprocal Fourier profile of a normalized starting strand. -/
noncomputable abbrev spectrum (i : Fin 29) (b : Bool) (u ω t : ℂ) :=
  BoundaryFibre.profile (forward ω) (backward ω) (strand i b u t)

/-- Dephase both physical rows first. The opposite source is itself
a witness in the set of all-conductor dephased torsion mates. -/
@[expose] def atTorsion (i : Fin 29) (b : Bool) (u t : ℂ) : Prop :=
  let x := strand i b u t
  let y := strand i (!b) u t
  x 0 = 1 ∧ (∀ j, IsOfFinOrder (x j)) ∧ y ∈ torsionMates x ∧
    torsionMates x = CongruenceTorus.Indexed.mateFibre (member i b u t) ∧
    (torsionMates x).Finite

/-- The normalized opposite row gives its original individual profile. -/
@[expose] def atFull (i : Fin 29) (b : Bool) (u ω t : ℂ) : Prop :=
  let x := strand i b u t
  let y := strand i (!b) u t
  let w := spectrum i (!b) u ω t
  x 0 = 1 ∧ y ∈ mates x ∧ w = individual i (!b) u ω t ∧ full ω w ∧
    (∀ z, z ∈ mates x ↔ unitRow z ∧ z ∈ actual ω w) ∧
    (mates x).Finite ∧ (torsionMates x).Finite

/-- Identical colours and opposite signed powers on the same labels.
Time 1 certifies that the motion is not constant. -/
@[expose] def oppositeRole : Prop :=
  (∀ j : Time, tone (word 16 false) j.val = tone (word 16 true) j.val ∧
    height (word 16 false) j = -height (word 16 true) j) ∧
  (height (word 16 false) 1 = 1 ∧ height (word 16 true) 1 = -1) ∧
  (∀ (b : Bool) (u t : ℂ), member 16 b u t = P17.letter b u t)

/-- P1–P29 in source order. P17 is the opposite-phase subcase.
No claim that the 29 presentations exhaust the circle list. -/
@[expose] def signedStarts : Prop :=
  oppositeRole ∧
  (∀ (i : Fin 29) (u ω : ℂ), IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
    (∀ (b : Bool) (t : ℂ), IsOfFinOrder t →
      atTorsion i b u t ∧ (t ^ 12 ≠ 1 ∨ i = 16 → atFull i b u ω t)) ∧
    ∃ E : Set ℂ, E.Finite ∧ ∀ t : ℂ, ‖t‖ = 1 → t ∉ E → ∀ b, atFull i b u ω t)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
