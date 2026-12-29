module

public import Cyc22SquareKeelRig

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem distinct_twin : ∀ x y : Key, ({1,10,x,y}:Finset Key).card=4 →
    (1:Key)≠x ∧ (1:Key)≠y ∧ (10:Key)≠x ∧ (10:Key)≠y ∧ x≠y := by decide

theorem nodes_ok {p : Rig} (h : p.ok) :
    p.N=p.nodes.keys ∧ Four p.nodes.a p.nodes.b p.nodes.c p.nodes.d := by
  cases p with
  | plain a =>
    change a.ok at h
    exact ⟨Loose.nodes_read a,Loose.nodes_ne h.1⟩
  | twin a =>
    change a.ok at h
    obtain ⟨u,v,w,t,r⟩ := distinct_twin a.x a.y h.2.2.2.1
    exact ⟨rfl,⟨(by decide : (1 : Key) ≠ 10),u,v,w,t,r⟩⟩

theorem leading_cut {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Rig} {Z : FiveSlots} {b : Bool} (k : p.ok) (z : rising Z)
    (e : trueFive (W q) p.dock (Harbor.anchor b) Z=0) : p.prune=0 := by
  obtain ⟨m,n,_⟩ := actual_sizes k
  have c := eleven_keys Z.keys
  have t := (five_keys z).1
  have x : (Z.keysᶜ).card=6 := by omega
  have y := row_size (Harbor.every_anchor b)
  have v := (rig_rank hq b k z).mpr e
  have a := necessary hq (bed_read false Z.keysᶜ (row3 (Harbor.anchor b)))
    (bed_read false p.M p.N) (by omega) (by omega) (by omega)
    (by rw [bed_size,m,n]; exact v)
  obtain ⟨r,f⟩ := nodes_ok k
  rw [x,y,r] at a
  by_contra no
  exact a (second_four f m no)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
