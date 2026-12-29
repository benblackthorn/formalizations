module

public import Cyc22SquareKeelRebuild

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

theorem test_iff {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {i j a b c d : Key} (ij : i≠j) (ab : a≠b) (G K : Key → ℂ) :
    admits q {a,b,c,d} {i,j} G K ↔
      test (another q i) (another q j) G K a b c d=0 :=
  ⟨test_at ij G K,rebuild hq ij ab G K⟩

theorem clear_at {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {X M N : Finset Key} {u v a b c d i j : Key}
    (lo : presents U l X {u,v}) (hi : presents V f M N)
    (x : X.card=7) (s : M.card+N.card=9) (uv : u≠v)
    (r : (M∩N).card=0) (holes : Xᶜ={a,b,c,d}) (miss : (M∪N)ᶜ={i,j})
    (ij : i≠j) (ab : a≠b) :
    (block q U V).rank<9 ↔
      test (another q i) (another q j) (spike q N u) (spike q N v) a b c d=0 := by
  rw [vacant hq lo hi x s uv r,holes,miss,test_iff hq ij ab]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
