module

public import Cyc22SquareKeelHulls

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

theorem faithful_val : ∀ a b : Key,a.val=b.val → a=b := by decide

theorem sort_three (S : Finset Key) (h : S.card=3) :
    ∃ a b c : Key,(a.val<b.val ∧ b.val<c.val) ∧ S={a,b,c} := by
  obtain ⟨a,p⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨b,c,n₁,n₂,n₃,t⟩ := marked_pair h p
  have ab : b.val≠a.val := fun e => n₁ (faithful_val _ _ e)
  have ac : c.val≠a.val := fun e => n₂ (faithful_val _ _ e)
  have bc : b.val≠c.val := fun e => n₃ (faithful_val _ _ e)
  have cases' : (a.val<b.val ∧ b.val<c.val) ∨ (a.val<c.val ∧ c.val<b.val) ∨
      (b.val<a.val ∧ a.val<c.val) ∨ (b.val<c.val ∧ c.val<a.val) ∨
      (c.val<a.val ∧ a.val<b.val) ∨ (c.val<b.val ∧ b.val<a.val) := by omega
  rcases cases' with h'|h'|h'|h'|h'|h'
  · refine ⟨a,b,c,?_,?_⟩
    · exact h'
    · exact t
  · refine ⟨a,c,b,?_,?_⟩
    · exact h'
    · rw [t]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]
  · refine ⟨b,a,c,?_,?_⟩
    · exact h'
    · rw [t]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm]
  · refine ⟨b,c,a,?_,?_⟩
    · exact h'
    · rw [t]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]
  · refine ⟨c,a,b,?_,?_⟩
    · exact h'
    · rw [t]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]
  · refine ⟨c,b,a,?_,?_⟩
    · exact h'
    · rw [t]
      ext t'
      simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
