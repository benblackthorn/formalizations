module

public import Cyc22SquareKeelTableWest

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

theorem lastHalf_all (r : Fin 12) (i : Key) : lastHalf r i := by
  rcases reed_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact other_0 i
  · exact other_1 i
  · exact other_2 i
  · exact other_3 i
  · exact other_4 i
  · exact other_5 i
  · exact other_6 i
  · exact other_7 i
  · exact other_8 i
  · exact other_9 i
  · exact other_10 i
  · exact other_11 i

theorem path {a : Plan} (d : a.ok) :
    (∃ i,quartz i=a) ∨ (∃ r i,crystal r i=a) := by
  obtain ⟨s,i,j,w,t⟩ := a
  cases s with
  | none =>
    left
    have h : i.val<j.val ∧ j.val<w.val ∧ w.val<t.val := d.1
    have m := bound11 t
    have x := h.2.1
    have y := h.2.2
    obtain ⟨k,e⟩ := prefixes i j h.1 (by omega)
    have p := firstHalf_all k
    unfold firstHalf at p
    rw [e] at p
    exact p w h.2.1 t h.2.2 d.2
  | some r =>
    right
    have h : i.val<j.val ∧ j.val<w.val ∧ t=0 := d.1
    obtain ⟨u,v,rfl⟩ := h
    exact ⟨r,lastHalf_all r i j u w v d.2⟩

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
