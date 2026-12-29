module

public import Cyc22SquareKeelHighPull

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

/-- Pair the row shore from the five selected keys with the column shore from p. -/
@[expose] def print65 (x : Crew) (y : Reel) (p : Rig) (Z : FiveSlots) : Cell :=
  (front65 x Z,rear65 y p)

theorem read65 (q : ℂ) (x : Crew) (y : Reel)
    {p : Rig} {Z : FiveSlots} (k : p.ok) (z : rising Z) :
    print65 x y p Z ∈ tier q 6 5 ↔ (block q (front65 x Z) (rear65 y p)).rank<9 := by
  obtain ⟨l,u,w⟩ := front_sizes x z
  obtain ⟨r,v,c⟩ := rear_sizes y k
  have a := (actual_sizes k).2.2
  rw [tier_read,positive_nine]
  constructor
  · exact fun t => t.1.2.2.2.2
  · intro rank
    have order : high (rear65 y p)<high (front65 x Z) := by
      simpa only [v,u] using (show (5:ℕ)<6 by decide)
    have fit : shared (rear65 y p)<low (front65 x Z) := by
      rw [c,w]
      exact Nat.lt_succ_of_le a
    exact ⟨⟨l,r,order,fit,rank⟩,u,v⟩

theorem print65_required {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {x : Crew} {y : Reel} {p : Rig} {Z : FiveSlots} (k : p.ok) (z : rising Z)
    (m : print65 x y p Z ∈ tier q 6 5) :
    p.prune=0 ∧ shadow p Z (rowMode x)=true := by
  rw [read65 q x y k z,front65,rear65,bed_rank hq] at m
  exact rig_necessary (twist_primitive hq _ _) k z m

theorem print65_paid {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (x : Crew) (y : Reel) {p : Rig} {Z : FiveSlots} (k : p.ok) (z : rising Z)
    (e : stamp p Z (rowMode x)=true) :
    print65 x y p Z ∈ tier q 6 5 := by
  rw [read65 q x y k z,front65,rear65,bed_rank hq]
  exact rig_sufficient (twist_primitive hq _ _) k z e

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
