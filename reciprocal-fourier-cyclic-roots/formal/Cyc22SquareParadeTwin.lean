module

public import Cyc22SquareBeaconLive

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

/-- Linear combination of the two characters on the short layer. -/
@[expose] noncomputable def shortWave (q : ℂ) (a b : Key) (α β : ℂ) (t : Key) :=
  α*W q (a*t)+β*W q (b*t)

/-- Both actual constraints are imposed at a common target key. -/
@[expose] def lines (q : ℂ) (X M N : Finset Key) (a b : Key) (u : Key → ℂ) (α β : ℂ) : Prop :=
  (∀ t∈M,packet q X u t = -shortWave q a b α β t) ∧
  (∀ t∈N,packet q X u t = shortWave q a b α β t)

theorem inter_zero {q α β : ℂ} {X M N : Finset Key} {a b : Key}
    {u : Key → ℂ} (law : lines q X M N a b u α β) :
    ∀ t∈M∩N,shortWave q a b α β t=0 := by
  intro t ht
  obtain ⟨m,n⟩ := Finset.mem_inter.mp ht
  linear_combination (1/2)*(law.1 t m) - (1/2)*(law.2 t n)

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
