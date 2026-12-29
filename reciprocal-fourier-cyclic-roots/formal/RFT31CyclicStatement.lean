module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import RFT31P17Statement
public import RFT31NineOrbitDefinitions
public import RFT31EdgeStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open BoundaryFibre

/-- Character table of the time group at the chosen root. -/
noncomputable abbrev forward (ω : ℂ) (k j : Time) := (ω ^ k.val) ^ j.val

/-- Conjugate of the forward character table. -/
noncomputable abbrev backward (ω : ℂ) (k j : Time) :=
  (starRingEnd ℂ) (forward ω k j)

/-- Sum of the shifted-to-unshifted ratios over the time group. -/
noncomputable abbrev period (x : Time → ℂ) (h : Time) :=
  ∑ j : Time, x (j + h) / x j

/-- Pooled target two at zero frequency and 54 elsewhere. -/
noncomputable abbrev pooled (k : Time) : ℂ := if k = 0 then 2 else 54

/-- Every letter has complex norm one. -/
@[expose] def unitRow (x : Time → ℂ) : Prop := ∀ j, ‖x j‖ = 1

/-- Two unit words with pooled ratio sum minus two away from zero. -/
@[expose] def isPair (x y : Time → ℂ) : Prop :=
  unitRow x ∧ unitRow y ∧ ∀ h : Time, h ≠ 0 → period x h + period y h = -2

/-- Partners normalized to one at time zero. -/
@[expose] def mates (x : Time → ℂ) : Set (Time → ℂ) := {y | y 0 = 1 ∧ isPair x y}

/-- Normalized partners all of whose letters have finite order. -/
@[expose] def torsionMates (x : Time → ℂ) : Set (Time → ℂ) :=
  {y | y ∈ mates x ∧ ∀ j, IsOfFinOrder (y j)}

/-- Normalized reciprocal Fourier fibre for a given target profile. -/
noncomputable abbrev actual (ω : ℂ) (w : Time → ℂ) :=
  fibre (forward ω) (backward ω) w 0

/-- Finite algebra and finite point set for the normalized Fourier fibre. -/
abbrev full (ω : ℂ) (w : Time → ℂ) := finiteFibre (forward ω) (backward ω) w 0

/-- Actual fixed row, actual opposite profile. No pooled spectrum is used
in place of an individual one. -/
@[expose] def fixedAt (b : Bool) (ξ ω t : ℂ) : Prop :=
  let x := P17.letter b ξ t
  let y := P17.letter (!b) ξ t
  let w := P17.power (!b) ξ ω t
  x 0 = 1 ∧ y ∈ mates x ∧ full ω w ∧
    (∀ z, z ∈ mates x ↔ unitRow z ∧ z ∈ actual ω w) ∧
    (mates x).Finite ∧ (torsionMates x).Finite

/-- Fixed-profile and torsion partner conditions for every torsion parameter of family 17. -/
@[expose] def p17AllTorsion : Prop :=
  ∀ (b : Bool) (ξ ω t : ℂ), IsPrimitiveRoot ξ 3 → IsPrimitiveRoot ω 26 →
    IsOfFinOrder t → fixedAt b ξ ω t ∧ (∀ j, IsOfFinOrder (P17.letter b ξ t j)) ∧
      P17.letter (!b) ξ t ∈ torsionMates (P17.letter b ξ t)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
