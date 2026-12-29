module

public import Cyc22SquareKeelLowPull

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

theorem strict_pair {N : Finset Key} (n : N.card=4) (y : Pair.Y ⊆ N) :
    ∃ x z : Key,x.val<z.val ∧ N={1,10,x,z} := by
  have whole : Pair.Y ∪ (N \ Pair.Y)=N := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · exact fun p => p.elim (fun t => y t) And.left
    · intro t
      by_cases e : i∈Pair.Y
      · exact Or.inl e
      · exact Or.inr ⟨t,e⟩
  have h : Pair.Y ∩ (N \ Pair.Y)=∅ := by
    ext t
    simp
  have c := Finset.card_union_add_card_inter Pair.Y (N \ Pair.Y)
  rw [whole,n,h,Finset.card_empty,show Pair.Y.card=2 by decide] at c
  have size : (N \ Pair.Y).card=2 :=
    Nat.add_left_cancel (show 2+(N \ Pair.Y).card=2+2 from c.symm)
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp size
  rw [e] at whole
  have ne : a.val≠b.val := fun k => ab (faithful_val _ _ k)
  rcases lt_or_gt_of_ne ne with p|p
  · refine ⟨a,b,p,?_⟩
    rw [←whole]
    ext i
    simp only [Pair.Y,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨b,a,p,?_⟩
    rw [←whole]
    ext i
    simp only [Pair.Y,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem twin_recover {M N : Finset Key} (e : M∩N=Pair.Y) :
    Pair.Y ∪ (N∪(M∪N)ᶜ)ᶜ=M := by
  rw [←e]
  ext i
  by_cases m : i∈M <;> by_cases n : i∈N <;> simp [m,n]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
