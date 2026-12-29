module

public import Cyc22SquareKeelLeft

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

theorem reading_nine {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {a b : Key}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (x : X.card=7) (ne : a≠b)
    (bad : (block q U V).rank<9) :
    ∃ u v : Key → ℂ,((∃ i∈X,u i≠0) ∨ (∃ i∈({a,b}:Finset Key),v i≠0)) ∧
      lines q X M N a b u (v a) (v b) := by
  have n := (lo.split (fun _ => 0)).1
  have y : ({a,b}:Finset Key).card=2 := by simp [ne]
  obtain ⟨w,nz,h⟩ := left_nine (U:=U) (V:=V) (by omega) bad
  exact ⟨_,_,original_nz lo f nz,read_lines hq lo hi h ne⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
