module

public import Cyc22EraseLiveThreeSlot

public section

/- Only the three cyclic pairs are needed. No source-level test takes a
   rank promise, a complex point, or an unlisted dependency among tickets. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
open scoped BigOperators Classical
open First (flat)

/-- Upper support test in the selected orientation. -/
@[expose] def seenHot (a : Bool) (R : Finset G) (x : Axis) : Prop :=
  if a then od x ∈ R else ev x ∉ R

/-- Lower support test in the selected orientation. -/
@[expose] def seenCold (a : Bool) (R : Finset G) (x : Axis) : Prop :=
  if a then ev x ∈ R else od x ∉ R

/-- Support and transform identities for an oriented view of two triads. -/
structure View (q : ℂ) (a : Bool) (R : Finset G) (t s : Triad)
    (f B D : Axis → ℂ) (b : ℂ) : Prop where
  input : ∀ x, f x ≠ 0 ↔ x ∈ Triple.triple t
  output : ∀ x, D x ≠ 0 ↔ x ∉ Triple.triple s
  upper : ∀ x, B x ≠ 0 ↔ seenHot a R x
  lower : ∀ x, B x - 2 * core q a f x ≠ 0 ↔ seenCold a R x
  slots : B = coat a (alone R) (core q a f) b
  readout : ∀ j, D j = beam q B (-(hand a j)) - 11*f j
  last : (doubled R).card = 1 → core q a f (other a) = 0
  none : (doubled R).card ≠ 1 → b = 0

variable {q : ℂ} {a : Bool} {R : Finset G} {t s : Triad}
variable {f B D : Axis → ℂ} {b : ℂ}

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
end
