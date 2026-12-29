module

public import Cyc22SquareKeelSilver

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

/-- Cell realization by two half frames and sorted unmarked data. -/
@[expose] def anyOpen (p : Cell) : Prop :=
  ∃ (x y : HalfFrame) (a : Head) (Z : FourSet), a.side=none ∧
    sortedData a Z ∧ issue x y.1 (halfMap y) a Z=p

/-- Cell realization by a half frame and a full frame with sorted marked data. -/
@[expose] def anyJoint (p : Cell) : Prop :=
  ∃ (x : HalfFrame) (y : FullFrame) (a : Head) (Z : FourSet) (r : Fin 5),
    a.side=some r ∧ sortedData a Z ∧ issue x y.1 (fullMap y) a Z=p

theorem partition {q : ℂ} {p : Cell} (h : p∈tier q 7 6) : anyOpen p ∨ anyJoint p := by
  obtain ⟨hp,t,u⟩ := (tier_read _ _ _ _).mp h
  obtain ⟨l,r,_,w,_⟩ := (positive_nine _ _).mp hp
  obtain ⟨x,Z,z,p₁⟩ := front_exists l t
  obtain ⟨f,M,N,hi,_,_,a,c,d⟩ := original_bits p.2
  have lf := (figures p.1).1
  have hf := (figures p.2).1
  by_cases k : (M∩N).card=0
  · obtain ⟨y,A,b,s,p₂⟩ := open_exists hi (by omega) (by omega) k
    exact .inl ⟨x,y,A,Z,b,⟨s,z⟩,Prod.ext p₁ p₂⟩
  · obtain ⟨y,A,i,b,s,p₂⟩ := closed_exists hi (by omega) (by omega) (by omega)
    exact .inr ⟨x,y,A,Z,i,b,⟨s,z⟩,Prod.ext p₁ p₂⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
