module

public import Cyc22SquareKeelFinalLeg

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

theorem sort_five (S : Finset Key) (s : S.card=5) :
    ∃ Z,rising Z ∧ S=Z.keys := by
  obtain ⟨u,p⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨⟨a,b,c,d⟩,⟨ab,bc,cd⟩,t⟩ := sort_four (S.erase u)
    (by rw [Finset.card_erase_of_mem p,s])
  change a.val<b.val at ab
  change b.val<c.val at bc
  change c.val<d.val at cd
  change S.erase u=({a,b,c,d}:Finset Key) at t
  have e := (Finset.insert_erase p).symm
  rw [t] at e
  have n : u∉({a,b,c,d}:Finset Key) := by rw [←t]; exact Finset.notMem_erase u S
  simp only [Finset.mem_insert,Finset.mem_singleton] at n
  have ua : u.val≠a.val := fun k => n (.inl (faithful_val _ _ k))
  have ub : u.val≠b.val := fun k => n (.inr (.inl (faithful_val _ _ k)))
  have uc : u.val≠c.val := fun k => n (.inr (.inr (.inl (faithful_val _ _ k))))
  have ud : u.val≠d.val := fun k => n (.inr (.inr (.inr (faithful_val _ _ k))))
  have span : (u.val<a.val ∧ a.val<b.val ∧ b.val<c.val ∧ c.val<d.val) ∨
      (a.val<u.val ∧ u.val<b.val ∧ b.val<c.val ∧ c.val<d.val) ∨
      (a.val<b.val ∧ b.val<u.val ∧ u.val<c.val ∧ c.val<d.val) ∨
      (a.val<b.val ∧ b.val<c.val ∧ c.val<u.val ∧ u.val<d.val) ∨
      (a.val<b.val ∧ b.val<c.val ∧ c.val<d.val ∧ d.val<u.val) := by omega
  rcases span with h|h|h|h|h
  · refine ⟨⟨u,a,b,c,d⟩,h,?_⟩
    unfold FiveSlots.keys
    exact e
  · refine ⟨⟨a,u,b,c,d⟩,h,?_⟩
    unfold FiveSlots.keys
    rw [e]
    ext t'
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]
  · refine ⟨⟨a,b,u,c,d⟩,h,?_⟩
    unfold FiveSlots.keys
    rw [e]
    ext t'
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]
  · refine ⟨⟨a,b,c,u,d⟩,h,?_⟩
    unfold FiveSlots.keys
    rw [e]
    ext t'
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]
  · refine ⟨⟨a,b,c,d,u⟩,h,?_⟩
    unfold FiveSlots.keys
    rw [e]
    ext t'
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
