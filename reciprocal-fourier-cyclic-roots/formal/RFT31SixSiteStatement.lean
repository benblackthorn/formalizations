module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

/-- Positions modulo thirteen in the gap calculation. -/
abbrev Site := ZMod 13
/-- Ordered pair of sites. -/
abbrev Edge := Site × Site
/-- First site minus second site modulo thirteen. -/
abbrev gap (p : Edge) := p.1 - p.2

/-- Pairs from the two site sets with the given difference. -/
abbrev atGap (I J : Finset Site) (h : Site) :=
  (I ×ˢ J).filter (fun p => gap p = h)

/-- Four times the ratio of values at the two sites. -/
noncomputable abbrev scaled (z : Site → ℂ) (p : Edge) :=
  (4 : ℂ) * (z p.1 / z p.2)

/-- Sum of scaled ratios over pairs at the given gap. -/
noncomputable abbrev readGap (I : Finset Site) (z : Site → ℂ) (h : Site) :=
  ∑ p ∈ atGap I I h, scaled z p

/-- The A table E−O, with the original positive lag convention. -/
@[expose] noncomputable def oddTarget (u : ℂ) (h : Site) : ℂ :=
  match h.val with
  | 0 => 24
  | 1 => 3*u
  | 2 => 0
  | 3 => -3
  | 4 => -3
  | 5 => 3
  | 6 => 6
  | 7 => 6
  | 8 => 3
  | 9 => -3
  | 10 => -3
  | 11 => 0
  | _ => 3*u^2

/-- No restriction on the conductor, field, or size of the six constants. -/
@[expose] def excluded : Prop :=
  ∀ (u : ℂ), u^3 = 1 → ∀ (I : Finset Site) (z : Site → ℂ),
    I.card = 6 → (∀ i ∈ I, z i ≠ 0) → ¬∀ h, readGap I z h = oddTarget u h

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
