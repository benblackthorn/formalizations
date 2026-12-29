module

public import Cyc22SquareKeelPrefix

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

/-- Rejection checks over all thirty-six prefixes at the given proposal. -/
@[expose] def Rejects (u : Fin 40) : Prop := ∀ k : Fin 36, window u k

theorem after_windows {u : Fin 40} {Z : FourSet} (h : Rejects u)
    (b : ascending Z) (yes : passes (proposal u).1.profile Z=true) :
    listed (proposal u).1 Z := by
  have m := bound11 Z.d
  have n := b.2.1
  have p := b.2.2
  obtain ⟨k,e⟩ := prefixes Z.a Z.b b.1 (by omega)
  have good := h k
  unfold window at good
  rw [e] at good
  have hit : (proposal u).2 = some Z ∨ passes (proposal u).1.profile Z=false :=
    good _ n _ p
  exact recorded (hit.resolve_right (fun bad => by rw [yes] at bad; cases bad))

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
