module

public import Cyc22SquareKeelErasure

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

theorem restore_nine {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {a b : Key}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (x : X.card=7) (ne : a≠b)
    (found : ∃ α β d,(α≠0 ∨ β≠0) ∧ panelTest q Xᶜ M N a b α β d) :
    (block q U V).rank<9 := by
  have n := (lo.split (fun _ => 0)).1
  have z : ({a,b}:Finset Key).card=2 := by simp [ne]
  obtain ⟨α,β,d,nz,test⟩ := found
  obtain ⟨y,_,k,w,a0,law⟩ := genuine_slot hq lo hi ne nz (from_panel hq test)
  exact drop_nine (by omega) k a0 law

theorem exact_nine {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {a b : Key}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (x : X.card=7) (s : M.card+N.card=9) (r : (M∩N).card≤1) (ne : a≠b) :
    (block q U V).rank<9 ↔
    ∃ α β d,(α≠0 ∨ β≠0) ∧ panelTest q Xᶜ M N a b α β d := by
  have h := Finset.card_union_add_card_inter M N
  refine ⟨?_,restore_nine hq lo hi x ne⟩
  intro bad
  obtain ⟨u,v,nz,law⟩ := reading_nine hq lo hi x ne bad
  exact ⟨_,_,_,effective hq x (by omega) nz law,get_panel hq law⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
