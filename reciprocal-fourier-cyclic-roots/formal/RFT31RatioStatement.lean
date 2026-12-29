module

public import RFT31ParityResult
public import RFT31SixSiteStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

/-- Equal or opposite at every paired time; signs can vary with the site. -/
@[expose] def splitRow (x : Time → ℂ) : Prop :=
  ∀ j, x (j+13) = x j ∨ x (j+13) = -x j

/-- Lag calibration specified on the source profile only. -/
@[expose] def calibrated (u ω : ℂ) (w : Time → ℂ) : Prop :=
  ∃ P : Time → ℂ, read (forward ω) P = w ∧
    ∀ i : R, P (base i) - P (alt i) = T39Six.oddTarget u i

/-- Half-period translate normalized at time zero. -/
noncomputable abbrev displaced (x : Time → ℂ) := dephase 0 (flip x)

/-- Ratio of reciprocal transform values at the parity anchor. -/
noncomputable abbrev ratio (B : Time → Time → ℂ) (x y : Time → ℂ) (b : Bool) : ℂ :=
  read B (inverse x) (anchor b) / read B (inverse y) (anchor b)

/-- Opposite scaling rules for paired blocks of the words and their reciprocals. -/
@[expose] def transports (x y : Time → ℂ) (s : Bool → ℂ) : Prop :=
  ∀ b : Bool, block y b = s b • block x b ∧
    block (inverse x) b = s b • block (inverse y) b

open scoped Classical

/-- Residues with opposite letters at their two lifts. -/
noncomputable abbrev occupied (x : Time → ℂ) : Finset R :=
  Finset.univ.filter (fun i => x (alt i) = -x (base i))

/-- Values of the word on even lifts. -/
noncomputable abbrev entries (x : Time → ℂ) (i : R) := x (base i)

/-- No point of the actual fibre admits the specified row splitting. -/
@[expose] def obstruction (ω : ℂ) (w : Time → ℂ) : Prop :=
  ∀ x ∈ actual ω w, ¬splitRow x

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
