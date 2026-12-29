module

public import Cyc22SquareKeelSpikes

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

theorem rank_check {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {P : Profile} {Z : FourSet} {k : ℕ}
    (lo : presents U l (Z.keys)ᶜ Y) (hi : presents V f P.M P.N)
    (p : P.check k) (z : Z.keys.card=4) (ab : Z.a≠Z.b) :
    (block q U V).rank<9 ↔ evaluate (W q) P Z=0 := by
  obtain ⟨_,s,ij,h,r⟩ := p
  have x : ((Z.keys)ᶜ).card=7 := by have h0 := eleven_keys Z.keys; omega
  have miss : ((Z.keys)ᶜ)ᶜ={Z.a,Z.b,Z.c,Z.d} := compl_compl _
  have uv : (1:Key)≠10 := by decide
  cases v : P.joint with
  | false =>
    rw [ite_eq_right (show ¬ P.joint=true by simp [v])] at r
    rw [Profile.holes,ite_eq_right (show ¬ P.joint=true by simp [v])] at h
    rw [vacant_cost q v]
    exact clear_at (u:=1) (v:=10) hq lo hi x s uv r miss h ij ab
  | true =>
    rw [ite_eq_left v] at r
    rw [Profile.holes,ite_eq_left v] at h
    have free : P.w∈(P.M∪P.N)ᶜ := by rw [h]; simp
    have er : ((P.M∪P.N)ᶜ).erase P.w={P.i,P.j} := by
      rw [h]
      exact Finset.erase_insert (by simp [r.2.1,r.2.2])
    rw [touched_cost q v]
    exact tied_at (u:=1) (v:=10) hq lo hi x s uv r.1 free miss er ij ab

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
