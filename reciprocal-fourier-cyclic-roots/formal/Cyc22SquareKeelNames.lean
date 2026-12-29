module

public import Cyc22SquareKeelLedger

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

theorem plain_data : ∀ i, sortedData (plain i).1 (plain i).2 := by decide +kernel
theorem plain_shape : ∀ i, (plain i).1.side=none := by decide +kernel

theorem pinned_data : ∀ i, sortedData (pinned i).1 (pinned i).2 := by decide +kernel
theorem pinned_shape : ∀ i, (pinned i).1.side=some (anchor i) ∧
    ratioWord (anchor i)≠10 := by decide +kernel

/-- The pairing is on both original key sets, not just one test value. -/
@[expose] def witness (e : Stamp) :=
  (e.1.profile.M,e.1.profile.N,e.2.keys)

theorem plain_unique : ∀ i j, witness (plain i)=witness (plain j) → i=j := by decide +kernel
theorem pinned_unique : ∀ i j, witness (pinned i)=witness (pinned j) → i=j := by decide +kernel

/-- Exact vanishing of the literal coefficient test at a stamp. -/
@[expose] def allExact (e : Stamp) : Prop := ∀ t : Key, literal e.1.profile e.2 t=0

theorem plain_cases : ∀ i : Fin 6,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide +kernel
theorem pinned_cases : ∀ i : Fin 15,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
  i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by decide +kernel

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
