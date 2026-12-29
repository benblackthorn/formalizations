module

public import Cyc22SquareBeaconCut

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

namespace Panel.Beacon

theorem zero_fixed {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {u : Key → ℂ}
    (x : X.card=7) (vsz : 7≤(M∪N).card)
    (law : fixed q X M N u 0) :
    ∀ t,packet q X u t=0 := by
  have z (t : Key) (ht : t∈M∪N) : packet q X u t=0 := by
    simpa using law t ht
  have eq : ThreeLaw q X ({0}:Finset Key) M N u (fun _ => 0) := by
    intro b t ht
    cases b
    · rw [z t (Finset.mem_union.mpr (.inl ht))]
      simp [trill,packet]
    · rw [z t (Finset.mem_union.mpr (.inr ht))]
      simp [trill,packet]
  have dead := trio_window hq x vsz eq (by intros; rfl)
  exact no_wave q dead

end Panel.Beacon

end Singleton

end Regular

end Grading

end Cyc22.Rect
