module

public import Cyc22SquareParadePlace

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

theorem physical_pair {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {l : Bool} {U : Shore} {X : Finset Key} {a b : Key}
    (lo : presents U l X {a,b}) (ne : a≠b) (f k : Bool)
    (u : Key → ℂ) (α β : ℂ) (t : Key) :
    (∑ i : ↥U,bundle l f X {a,b} u (pairValue a α β) i.val*addr q i.val (label k t)) =
      factorBit l k*(packet q X u t +
        factorBit true f*factorBit true k*shortWave q a b α β t) := by
  rw [split_bundle lo f u (pairValue a α β) (fun i => addr q i (label k t)),
    right_wave hq,right_wave hq,pair_packet q ne]
  cases l <;> cases f <;> cases k <;> simp [factorBit] <;> ring

theorem witness_slot {l : Bool} {X : Finset Key} {a b : Key}
    {α β : ℂ} (u : Key → ℂ) (f : Bool) (ne : a≠b) (nz : α≠0 ∨ β≠0) :
    ∃ i∈({a,b}:Finset Key),bundle l f X {a,b} u (pairValue a α β) (label (!l) i)≠0 := by
  have t : factorBit true f≠0 := by cases f <;> simp [factorBit]
  rcases nz with g|g
  · refine ⟨a,by simp,?_⟩
    rw [bundle,draw_away,draw_here _ (by simp : a∈({a,b}:Finset Key)),zero_add]
    exact mul_ne_zero t (by simp [pairValue,g])
  · refine ⟨b,by simp,?_⟩
    rw [bundle,draw_away,draw_here _ (by simp : b∈({a,b}:Finset Key)),zero_add]
    exact mul_ne_zero t (by simp [pairValue,ne.symm,g])

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
