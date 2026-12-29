module

public import Cyc22SquareKeelRotate

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- Cyclic coefficients of a doubled burst with diagonal correction. -/
@[expose] def jetBurst (N : Finset Key) (y z : Key) : Coeff :=
  scale 2 (fun a => ∑ t∈N, pulse ((y-z)*t) a) -
    scale (if z=y then 11 else 0) (pulse 0)

/-- First integer profile column with the joint-case subtraction. -/
@[expose] def jetA (P : Profile) (z : Key) : Coeff :=
  if P.joint then jetBurst P.N 1 z - jetBurst P.N 10 z else jetBurst P.N 1 z

/-- Second integer profile column from a hole mass or a burst. -/
@[expose] def jetB (P : Profile) (z : Key) : Coeff :=
  if P.joint then pulse (-z*P.w) else jetBurst P.N 10 z

section
variable {R : Type} [CommRing R] {f : Key → R}

theorem burst_mass (hf : Wave f) (N : Finset Key) (y z : Key) :
    mass (jetBurst N y z) f=burst f N y z := by
  rw [jetBurst,mass_sub,mass_scale,mass_scale,mass_pulse,hf.one,
    mass_sum N (fun t => pulse ((y-z)*t)) f]
  simp only [mass_pulse]
  unfold burst
  by_cases e : z=y <;> simp [e]

theorem limb_mass (hf : Wave f) (P : Profile) (z : Key) :
    mass (jetA P z) f = limbs f P z := by
  unfold jetA limbs
  split
  · rw [mass_sub,burst_mass hf,burst_mass hf]
  · exact burst_mass hf _ _ _

theorem rest_mass (hf : Wave f) (P : Profile) (z : Key) :
    mass (jetB P z) f = rest f P z := by
  unfold jetB rest
  split
  · exact mass_pulse _ _
  · exact burst_mass hf _ _ _
end

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
