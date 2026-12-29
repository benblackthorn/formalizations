module

public import RFT31PacketLiteral
public import RFT31CyclicStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

open NinthRoster

/-- False is A. The order is the original signed TSV order, not orbit order. -/
abbrev word (i : Fin 29) (b : Bool) : ℕ := if b then (ordered i).2 else (ordered i).1

/-- Selected strand of the starting pair at the chosen parameter. -/
noncomputable abbrev member (i : Fin 29) (b : Bool) (u t : ℂ) :=
  shore (word i b) u t

/-- Reciprocal Fourier profile of the selected strand. -/
noncomputable abbrev individual (i : Fin 29) (b : Bool) (u ω t : ℂ) :=
  BoundaryFibre.profile (CyclicFibre.forward ω) (CyclicFibre.backward ω) (member i b u t)

/-- Fix b and take the other row's reciprocal profile. -/
@[expose] def exactFibre (i : Fin 29) (b : Bool) (u ω t : ℂ) : Prop :=
  let x := member i b u t
  let w := individual i (!b) u ω t
  CyclicFibre.full ω w ∧
    (‖t‖ = 1 → ∀ z, z ∈ CyclicFibre.mates x ↔
      CyclicFibre.unitRow z ∧ z ∈ CyclicFibre.actual ω w)

/-- Zero is not a parameter. The common finite union works for both shores. -/
@[expose] def generic29 : Prop :=
  ∀ (i : Fin 29) (u ω : ℂ), IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
    ∃ E : Set ℂ, E.Finite ∧
      ∀ t : ℂ, t ≠ 0 → t ∉ E → ∀ b : Bool, exactFibre i b u ω t

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot
