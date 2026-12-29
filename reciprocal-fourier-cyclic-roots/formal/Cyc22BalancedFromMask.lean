module

public import Cyc22BalancedPhysical
public import Cyc22BalancedCyclicLift

/-!
# The original one-overlap positive filter gives one table on every scale
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The row site, column center and long-column parity are fixed BEFORE
the scale is specified. Neither triple shape nor D ⊆ C is assumed. -/
theorem from_mask {q : C22ProjectiveRoot} {U V : Shore} (p : (U,V) ∈ balancedOne q) :
    ∃ y z : F, ∃ ε : Fin 2, ∀ k : F, k ≠ 0 →
      ∃ (P : Panel) (h : Tab), Labels U V P y k z ε ∧ Lift P.cut h := by
  obtain ⟨g⟩ := chart_of_mask p
  refine ⟨g.y,g.z,g.ε,?_⟩
  intro k hk
  obtain ⟨h,hh⟩ := (g.physical hk).lift
  exact ⟨g.panel k hk,h,g.labels hk,hh⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
