module

public import Cyc22SquareKeelOrder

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

/-- Strict increase of the natural representatives of four keys. -/
@[expose] def ascending (Z : FourSet) : Prop :=
  Z.a.val<Z.b.val ∧ Z.b.val<Z.c.val ∧ Z.c.val<Z.d.val

instance (Z : FourSet) : Decidable (ascending Z) := by unfold ascending; infer_instance

theorem sort_four (S : Finset Key) (s : S.card=4) :
    ∃ Z,ascending Z ∧ S=Z.keys := by
  obtain ⟨u,p⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨a,b,c,⟨ab,bc⟩,t⟩ := sort_three (S.erase u)
    (by rw [Finset.card_erase_of_mem p,s])
  have e := (Finset.insert_erase p).symm
  rw [t] at e
  have n : u∉({a,b,c}:Finset Key) := by rw [←t]; exact Finset.notMem_erase u S
  simp only [Finset.mem_insert,Finset.mem_singleton] at n
  have ua : u.val≠a.val := fun k => n (.inl (faithful_val _ _ k))
  have ub : u.val≠b.val := fun k => n (.inr (.inl (faithful_val _ _ k)))
  have uc : u.val≠c.val := fun k => n (.inr (.inr (faithful_val _ _ k)))
  have cases' : u.val<a.val ∨ (a.val<u.val ∧ u.val<b.val) ∨
    (b.val<u.val ∧ u.val<c.val) ∨ c.val<u.val := by omega
  rcases cases' with h'|h'|h'|h'
  · refine ⟨⟨u,a,b,c⟩,?_,?_⟩
    · change u.val<a.val ∧ a.val<b.val ∧ b.val<c.val
      omega
    · unfold FourSet.keys
      exact e
  · refine ⟨⟨a,u,b,c⟩,?_,?_⟩
    · change a.val<u.val ∧ u.val<b.val ∧ b.val<c.val
      omega
    · unfold FourSet.keys
      rw [e]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]
  · refine ⟨⟨a,b,u,c⟩,?_,?_⟩
    · change a.val<b.val ∧ b.val<u.val ∧ u.val<c.val
      omega
    · unfold FourSet.keys
      rw [e]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]
  · refine ⟨⟨a,b,c,u⟩,?_,?_⟩
    · change a.val<b.val ∧ b.val<c.val ∧ c.val<u.val
      omega
    · unfold FourSet.keys
      rw [e]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
