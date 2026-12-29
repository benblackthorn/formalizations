module

public import Cyc22SquareKeelNamed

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

theorem asc_keys {Z : FourSet} (h : ascending Z) :
    Z.keys.card=4 ∧ Z.a≠Z.b := by
  have ab : Z.a≠Z.b := fun e => ne_of_lt h.1 (congrArg ZMod.val e)
  have ac : Z.a≠Z.c := fun e => ne_of_lt (lt_trans h.1 h.2.1) (congrArg ZMod.val e)
  have ad : Z.a≠Z.d := fun e =>
    ne_of_lt (lt_trans h.1 (lt_trans h.2.1 h.2.2)) (congrArg ZMod.val e)
  have bc : Z.b≠Z.c := fun e => ne_of_lt h.2.1 (congrArg ZMod.val e)
  have bd : Z.b≠Z.d := fun e => ne_of_lt (lt_trans h.2.1 h.2.2) (congrArg ZMod.val e)
  have cd : Z.c≠Z.d := fun e => ne_of_lt h.2.2 (congrArg ZMod.val e)
  exact ⟨by simp [FourSet.keys,ab,ac,ad,bc,bd,cd],ab⟩

theorem head_three {a : Head} (h : a.sorted) :
    a.i≠a.j ∧ a.i≠a.w ∧ a.j≠a.w := by
  exact ⟨fun e => ne_of_lt h.1 (congrArg ZMod.val e),
    fun e => ne_of_lt (lt_trans h.1 h.2) (congrArg ZMod.val e),
    fun e => ne_of_lt h.2 (congrArg ZMod.val e)⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
