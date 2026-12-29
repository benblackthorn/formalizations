module

public import Cyc22SquareKeelProspects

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

/-- Occurrence of the data in the plain or pinned list. -/
@[expose] def listed (a : Head) (Z : FourSet) : Prop :=
  (∃ i,plain i=(a,Z)) ∨ (∃ i,pinned i=(a,Z))

theorem recorded {i : Fin 40} {Z : FourSet} (m : (proposal i).2=some Z) :
    listed (proposal i).1 Z := by
  have cert : ∀ k : Fin 40, (proposal k).2=none ∨
      (∃ j,(proposal k).1=(plain j).1 ∧ (proposal k).2=some (plain j).2) ∨
      (∃ j,(proposal k).1=(pinned j).1 ∧ (proposal k).2=some (pinned j).2) := by decide +kernel
  rcases cert i with h|⟨j,a,b⟩|⟨j,a,b⟩
  · rw [m] at h
    cases h
  · exact .inl ⟨j,Prod.ext a.symm (Option.some.inj (b.symm.trans m))⟩
  · exact .inr ⟨j,Prod.ext a.symm (Option.some.inj (b.symm.trans m))⟩

/-- Coverage by proposals for ordered heads passing the size-six and secant checks. -/
abbrev cut6 (r : Kind) (x : Key) :=
  ∀ y : Key,x.val<y.val → ∀ z : Key,y.val<z.val →
    (Head.mk r x y z).profile.check 6 → (Head.mk r x y z).first=0 →
      ∃ i,(proposal i).1=Head.mk r x y z

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
