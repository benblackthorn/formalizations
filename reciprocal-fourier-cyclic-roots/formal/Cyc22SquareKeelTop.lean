module

public import Cyc22SquareKeelSketch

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

theorem nodes_read (a : Plan) : a.profile.N=a.nodes.keys := by
  unfold Plan.profile
  cases a.side <;> rfl

theorem nodes_ne {a : Plan} (h : a.order) :
    Four a.nodes.a a.nodes.b a.nodes.c a.nodes.d := by
  apply distinct4
  unfold Plan.nodes
  cases e : a.side with
  | none =>
    have t := h.2.2
    rw [e] at t
    exact ⟨h.1,h.2.1,t⟩
  | some i => exact reed_sorted i

theorem test_zero {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {a : Plan} {Z : FourSet}
    (lo : presents U l (Z.keys)ᶜ Y) (hi : presents V f a.profile.M a.profile.N)
    (h : usable a Z) (bad : (block q U V).rank<9) :
    a.test=0 ∧ passes a.profile Z=true := by
  obtain ⟨z,ab⟩ := asc_keys h.2
  refine ⟨?_,passes_of_labels hq lo hi h.1.2 z ab bad⟩
  have x := eleven_keys Z.keys
  have y : Y.card=2 := by decide
  have v := (hi.split (fun _ => 0)).1
  have m := h.1.2.1
  have n := h.1.2.2.1
  have no := necessary hq lo hi (by omega) (by omega) (by omega) (by omega)
  have k : ((Z.keys)ᶜ).card=7 := by omega
  rw [k,y,nodes_read] at no
  by_contra fail
  exact no (first_four (nodes_ne h.1.1) m fail)

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
