module

public import Cyc22ErasePatchRows

public section

/- The point and its actual support on the saturated patch must be
   supplied. The localization uses precisely the same residue.
   No line statement is expanded to manufacture a support test. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Marked point values and exact time and frequency zero sets in the patch. -/
structure Site (c : Choice q k h w) (p : special c →ₐ[ℂ] ℂ) : Prop where
  markR : p (specialize (base c) (radial c)) = 0
  markX : ∀ i, p (specialize (base c) (coord c (.time i))) = wave q w i
  markD : ∀ i, p (specialize (base c) (coord c (.first i))) = h i
  markU : ∀ j, p (specialize (base c) (coord c (.second j))) = u0 q h j
  timeSet : ∀ i, wave q w i = 0 ↔ i ∈ A q k
  freqSet : ∀ j, wave q (wave q w) j = 0 ↔ j ∈ B q k

variable {c : Choice q k h w} {p : special c →ₐ[ℂ] ℂ}
variable {φ : After c →ₐ[ℂ] R} {η : Fibre (φ (base c)) →ₐ[ℂ] ℂ}

end Cyc22.LengthInterface.Erasure.Moving.Patch
end
