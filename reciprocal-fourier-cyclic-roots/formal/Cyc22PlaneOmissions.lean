module

public import Cyc22PlaneSplit
import Cyc22PaleyEightNoSpareDisjoint
import Cyc22CenteredFreeFrequencies

/-! The complement of nine retained keys, not just the original hole. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem three_slots {q : C22ProjectiveRoot} {C : Keys} {S : Signal} {x : F}
    (hc : C.card = 8) (hx : x ∉ C) (hp : Zeros C (ft q S)) :
    ∃ u v : F, x ≠ u ∧ x ≠ v ∧ u ≠ v ∧ Within {x, u, v} (ft q S) := by
  have hn : (insert x C).card = 9 := by rw [Finset.card_insert_of_notMem hx, hc]
  obtain ⟨u, v, huv, hu, hv, miss⟩ := EvenCenter.Upper.missing_pair hn
  refine ⟨u, v, ?_, ?_, huv, ?_⟩
  · exact fun e => hu (Finset.mem_insert.mpr (Or.inl e.symm))
  · exact fun e => hv (Finset.mem_insert.mpr (Or.inl e.symm))
  · intro t ht
    by_cases hn : t ∈ insert x C
    · rcases Finset.mem_insert.mp hn with he | hh
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact (ht (hp t hh)).elim
    · rcases miss t hn with rfl | rfl <;> simp

theorem retained {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {x : F}
    (g : ChannelsAt q X Y C D A B) (d : Disjoint X Y)
    (hn : (X ∪ Y).card = 9) (hc : C.card = 8) (hx : x ∉ C) :
    ft q (A + B) x ≠ 0 := by
  intro h
  obtain ⟨span, _, _, keep⟩ := EightField.NoSpare.plus_row g d
  have z : Zeros (insert x C) (ft q (A + B)) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | e
    · exact h
    · exact g.plus t e
  apply keep
  have hi : (insert x C).card = 9 := by rw [Finset.card_insert_of_notMem hx, hc]
  exact prime_cut span z (hn.trans hi.symm).le

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
