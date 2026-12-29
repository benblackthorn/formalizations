module

public import Cyc22SquareParadePair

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

theorem physical_zero {q α β : ℂ} (hq : IsPrimitiveRoot q 22)
    {l f : Bool} {U V : Shore} {X M N : Finset Key} {a b : Key} {u : Key → ℂ}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (ne : a≠b) (law : lines q X M N a b u α β) (j : ↥V) :
    (∑ i∈U,bundle l f X {a,b} u (pairValue a α β) i*addr q i j.val) = 0 := by
  rw [←site_sum U (fun i => bundle l f X {a,b} u (pairValue a α β) i*addr q i j.val)]
  rcases Over.display hi j.property with ⟨t,m,e⟩|⟨t,n,e⟩
  · rw [←e,physical_pair hq lo ne,law.1 t m]
    cases f <;> simp [factorBit]
  · rw [←e,physical_pair hq lo ne,law.2 t n]
    cases f <;> simp [factorBit]

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
