module

public import Cyc22SquareKeelResist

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

/-- The positive direction uses all eleven integer bins. -/
@[expose] def complete (P : Profile) (Z : FourSet) : Bool :=
  decide (∀ i : Key,literal P Z i=0)

theorem positive_at {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {P : Profile} {Z : FourSet} {k : ℕ}
    (lo : presents U l (Z.keys)ᶜ Y) (hi : presents V f P.M P.N)
    (p : P.check k) (z : Z.keys.card=4) (ab : Z.a≠Z.b)
    (ok : complete P Z=true) : (block q U V).rank<9 :=
  (rank_check hq lo hi p z ab).mpr (vanished hq (of_decide_eq_true ok))

theorem first_test {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {P : Profile} {Z : FourSet}
    (lo : presents U l (Z.keys)ᶜ Y) (hi : presents V f P.M P.N)
    (p : P.check 6) (z : Z.keys.card=4)
    (bad : (block q U V).rank<9)
    {a b c : Key} (e : P.N={a,b,c})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : secant (vane P.M) a b c=0 := by
  have x := eleven_keys Z.keys
  have y : Y.card=2 := by decide
  have v := (hi.split (fun _ => 0)).1
  have m := p.1
  have n := p.2.1
  have no := necessary hq lo hi (by omega) (by omega) (by omega) (by omega)
  have k : ((Z.keys)ᶜ).card=7 := by omega
  rw [k,y,e] at no
  by_contra fail
  exact no (three_decide ab ac bc m fail)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
