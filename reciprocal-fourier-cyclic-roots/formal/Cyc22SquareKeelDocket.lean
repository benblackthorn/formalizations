module

public import Cyc22SquareKeelCompact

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

/-- A ray pass alone is not admission. Every one must name an
entire address in the separately tested affirmative lists. -/
@[expose] def filed (a : Plan) (Z : FourSet) : Prop :=
  (∃ i,dry i=(a,Z)) ∨ (∃ i,wet i=(a,Z))

instance (a : Plan) (Z : FourSet) : Decidable (filed a Z) := by
  unfold filed
  infer_instance

/-- Filing condition for increasing suffixes at a fixed prefix in the seven-five case. -/
abbrev window75 (a : Plan) (k : Fin 36) :=
  ∀ c : Key, (prefixKeys k).2.val<c.val → ∀ d : Key,c.val<d.val →
    passes a.profile ⟨(prefixKeys k).1,(prefixKeys k).2,c,d⟩=true →
    filed a ⟨(prefixKeys k).1,(prefixKeys k).2,c,d⟩

/-- Requirement that a zero area test gives successful filing at every prefix. -/
@[expose] def secure (a : Plan) : Prop := a.test=0 → ∀ k,window75 a k

theorem barred (a : Plan) (h : a.test≠0) : secure a :=
  fun z => (h z).elim

theorem reclaim {a : Plan} {Z : FourSet} (d : ascending Z) (s : secure a)
    (h : a.test=0) (e : passes a.profile Z=true) : filed a Z := by
  have m := bound11 Z.d
  have x := d.2.1
  have y := d.2.2
  obtain ⟨k,r⟩ := prefixes Z.a Z.b d.1 (by omega)
  have f := s h k
  unfold window75 at f
  rw [r] at f
  exact f Z.c d.2.1 Z.d d.2.2 e

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
