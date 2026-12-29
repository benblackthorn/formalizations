module

public import Cyc22SquareKeelJoint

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

theorem vacant {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {a b : Key}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (x : X.card=7) (s : M.card+N.card=9) (ne : a≠b) (r : (M∩N).card=0) :
    (block q U V).rank<9 ↔
      admits q Xᶜ (M∪N)ᶜ (spike q N a) (spike q N b) := by
  rw [exact_nine hq lo hi x s (by omega) ne]
  constructor
  · rintro ⟨α,β,d,nz,t⟩
    exact ⟨α,β,d,nz,(plain_panel (X:=X) r _ _ _ _ _).mp t⟩
  · rintro ⟨α,β,d,nz,t⟩
    exact ⟨α,β,d,nz,(plain_panel (X:=X) r _ _ _ _ _).mpr t⟩

theorem occupied {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {a b h w : Key}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    (x : X.card=7) (s : M.card+N.card=9) (ne : a≠b)
    (r : M∩N={h}) (free : w∈(M∪N)ᶜ) :
    (block q U V).rank<9 ↔
      admits q Xᶜ (((M∪N)ᶜ).erase w) (singleSpike q N a b h) (another q w) := by
  rw [exact_nine hq lo hi x s (by rw [r,Finset.card_singleton]) ne]
  exact share hq x s r free a b

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
