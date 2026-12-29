module

public import Cyc22SquareParadeCoeff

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

theorem genuine_slot {q α β : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {a b : Key} {u : Key → ℂ}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (ne : a≠b) (nz : α≠0 ∨ β≠0) (law : lines q X M N a b u α β) :
    ∃ y∈({a,b}:Finset Key),label (!l) y∈U ∧
      ∃ w : Site → ℂ,w (label (!l) y)≠0 ∧
        ∀ j : ↥V,(∑ i∈U,w i*addr q i j.val)=0 := by
  obtain ⟨y,h,n⟩ := witness_slot (l:=l) (X:=X) u f ne nz
  exact ⟨y,h,(lo.one y).mpr h,_,n,physical_zero hq lo hi ne law⟩

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
