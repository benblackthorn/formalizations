module

public import Cyc22SquareKeelLabel65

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

theorem every65 {q : ℂ} {c : Cell} (m : c∈tier q 6 5) :
    ∃ (x : Crew) (y : Reel) (p : Rig) (Z : FiveSlots),
      p.ok ∧ rising Z ∧ highMode y=p.full ∧ print65 x y p Z=c := by
  obtain ⟨hp,t,u⟩ := (tier_read _ _ _ _).mp m
  obtain ⟨l,r,_,w,_⟩ := (positive_nine _ _).mp hp
  obtain ⟨a,X,Y,lo,_,_,sx,sy,_⟩ := original_bits c.1
  obtain ⟨f,M,N,hi,_,_,sm,sn,d⟩ := original_bits c.2
  have frontLong : X.card=6 := sx.trans t
  have rearLong : M.card=5 := sm.trans u
  have frontShort : Y.card=3 := by
    have sum := congrArg Finset.card (read_bed lo)
    rw [bed_size,frontLong,l] at sum
    exact Nat.add_left_cancel (show 6+Y.card=6+3 from sum)
  have rearShort : N.card=4 := by
    have sum := congrArg Finset.card (read_bed hi)
    rw [bed_size,rearLong,r] at sum
    exact Nat.add_left_cancel (show 5+N.card=5+4 from sum)
  have lowRead : low c.1=3 := by
    exact sy.symm.trans frontShort
  have overlap : (M∩N).card≤2 := by
    rw [d]
    exact Nat.le_of_lt_succ (by simpa only [lowRead] using w)
  obtain ⟨x,Z,z,e⟩ := front_preimage lo frontLong frontShort
  obtain ⟨y,p,k,i,h⟩ := rear_preimage hi rearLong rearShort overlap
  exact ⟨x,y,p,Z,k,z,i,Prod.ext e h⟩

theorem recover65 {x x' : Crew} {y y' : Reel} {p p' : Rig} {Z Z' : FiveSlots}
    (u : p.ok) (v : p'.ok) (z : rising Z) (z' : rising Z')
    (a : highMode y=p.full) (b : highMode y'=p'.full)
    (e : print65 x y p Z=print65 x' y' p' Z') :
    x=x' ∧ y=y' ∧ Z.keys=Z'.keys ∧ p.M=p'.M ∧ p.N=p'.N := by
  obtain ⟨r,t⟩ := front_inverse (x:=x) (y:=x') z z' (congrArg Prod.fst e)
  obtain ⟨s,h,j⟩ := rear_inverse u v a b (congrArg Prod.snd e)
  exact ⟨r,s,t,h,j⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
