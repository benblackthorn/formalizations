module

public import Cyc22SquareKeelEarly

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- Front support from the transformed complement of the quadruple and the fixed pair. -/
@[expose] def front (x : HalfFrame) (Z : FourSet) : Shore :=
  bed x.1 (travel (halfMap x) ((Z.keys)ᶜ)) (travel (halfMap x) Y)

/-- Rear support from the transformed profile sets and the chosen parity. -/
@[expose] def rear (f : Bool) (g : Code) (a : Head) : Shore :=
  bed f (travel g a.profile.M) (travel g a.profile.N)

theorem front_exists {L : Shore} (s : L.card=9) (m : high L=7) :
    ∃ (x : HalfFrame) (Z : FourSet), ascending Z ∧ front x Z=L := by
  obtain ⟨l,X,B,lo,_,_,u,v,_⟩ := original_bits L
  have f := (figures L).1
  obtain ⟨x,b,p⟩ := half_preimage l (show B.card=2 by omega)
  obtain ⟨Z,hz⟩ := back_image (halfMap x) Xᶜ
  have z : Z.card=4 := by
    have k := eleven_keys X
    rw [←moved_card (halfMap x) Z,hz]
    omega
  obtain ⟨W',r,t⟩ := sort_four Z z
  refine ⟨x,W',r,?_⟩
  rw [front,b,p,move_compl,←t,hz,compl_compl]
  exact read_bed lo

theorem front_identical {x y : HalfFrame} {Z T : FourSet}
    (z : ascending Z) (t : ascending T) (e : front x Z=front y T) :
    x=y ∧ Z.keys=T.keys := by
  have sz (B : FourSet) (b : ascending B) : Y.card<((B.keys)ᶜ).card := by
    have k := (asc_keys b).1
    have h := eleven_keys B.keys
    have u : Y.card=2 := by decide
    omega
  obtain ⟨b,h,c⟩ := bed_inverse
    (by rw [moved_card,moved_card]; exact sz Z z)
    (by rw [moved_card,moved_card]; exact sz T t) e
  have d := half_inverse b c
  subst y
  have p := travel_cancel _ h
  exact ⟨rfl,by simpa only [compl_compl] using congrArg (fun S : Finset Key => Sᶜ) p⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
