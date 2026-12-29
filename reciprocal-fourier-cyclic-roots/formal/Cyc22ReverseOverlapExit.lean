module

public import Cyc22ReverseOverlapForcing
public import Cyc22ReverseQuarticImpossible

/-! Exclude the one-overlap branch of the original ordered reverse filter, at the same q. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

theorem no_single {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U, V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1)) :
    doubles U ≠ 1 := by
  intro hu
  obtain ⟨R, S, C, D, h, e, c, _, he, hs, z⟩ := raw_supply hp hu
  have forced : Forcing (R ∪ S)ᶜ (S.erase 0) D (secondE (negative (key e))) :=
    Vanishes.forces h z he hs c.three
  exact impossible c forced

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
