module

public import Cyc22SquareParadeTurn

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

/-- First coefficient at a designated position and the second elsewhere. -/
@[expose] noncomputable def pairValue (a : Key) (α β : ℂ) (y : Key) :=
  if y=a then α else β

theorem pair_packet (q : ℂ) {a b : Key} (ne : a≠b) (α β : ℂ) (t : Key) :
    packet q {a,b} (pairValue a α β) t = shortWave q a b α β t := by
  rw [packet,Finset.sum_insert (by simp [ne]),Finset.sum_singleton,shortWave]
  simp [pairValue,ne.symm]

theorem right_wave {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (X : Finset Key) (u : Key → ℂ) (l k : Bool) (t : Key) :
    (∑ x∈X,u x*addr q (label l x) (label k t)) =
    factorBit l k*packet q X u t := by
  rw [packet,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [addr,signed_entry hq]
  change _=factorBit l k*(u x*tone q (x*t))
  ring

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
