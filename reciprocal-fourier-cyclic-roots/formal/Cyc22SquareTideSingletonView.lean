module

public import Cyc22SquareTideLayerRead

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem one_sensor {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {s : ℕ} (t : 1<s) (w : s≤5) (l f : Bool) (a h : Key)
    {Z N : Finset Key} (z : Z.card=2)
    (c : N.card=s) (u : 0∉N) (e : s=5 → f=false) :
    (rowOne l a Z,colOne f h N)∈slab q 1 s ↔ 0∉Z ∧ duet Z N := by
  rw [rowOne,colOne,actual_read (rowOne_ok l a z) (colOne_ok f h w c u e) t,
    ←move_meet,moved_card,(occupied_read u).2,Finset.card_empty,bed_rank hq,
    and_iff_right (by decide : 0<1)]
  exact singleton_rule (twist_primitive hq _ _) z u
    (by simpa only [c] using w)
    (by rw [c]; exact lt_trans (by decide : 0 < 1) t)

theorem one_hole (h : Key) {N : Finset Key} (n : 0∉N) :
    (travel (slide h) (occupied N) ∪ travel (slide h) N)ᶜ={h} := by
  rw [←move_union,←move_compl,(occupied_read n).1,slide_zero]

theorem rowOne_inverse {l f : Bool} {a b : Key}
    {Z T : Finset Key} (z : Z.card=2) (k : T.card=2)
    (r : rowOne l a Z=rowOne f b T) :
    l=f ∧ a=b ∧ Z=T := by
  obtain ⟨d,u,v⟩ := slice_ident (rowOne_ok l a z) (rowOne_ok f b k) r
  rw [slide_zero,slide_zero] at v
  have eq : a=b := Finset.mem_singleton.mp (by rw [←v]; simp)
  subst b
  have t := congrArg (fun B : Finset Key => Bᶜ) (travel_cancel _ u)
  exact ⟨d,rfl,by simpa using t⟩

theorem colOne_inverse {l f : Bool} {a b : Key} {s : ℕ} (w : s≤5)
    {N T : Finset Key} (c : N.card=s) (d : T.card=s)
    (n : 0∉N) (p : 0∉T) (e : s=5 → l=false) (g : s=5 → f=false)
    (r : colOne l a N=colOne f b T) :
    l=f ∧ a=b ∧ N=T := by
  obtain ⟨bit,u,v⟩ := slice_ident (colOne_ok l a w c n e) (colOne_ok f b w d p g) r
  have k := one_hole a n
  rw [u,v,one_hole b p] at k
  have eq : b=a := Finset.mem_singleton.mp (by rw [←k]; simp)
  subst b
  exact ⟨bit,rfl,travel_cancel _ v⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
