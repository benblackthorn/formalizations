module

public import Cyc22EraseSplitFibre

public section

/- Three disjoint four-element fibres cannot fit in eleven keys.
   No finite stabilizer table, automorphism action on complex
   coefficients, or classification of the two sign sets is needed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
open scoped BigOperators Classical

theorem next_cell (T : Finset F) (small : T.card ≤ 8) :
    ∃ y : F, y ≠ 0 ∧ y ∉ T := by
  have k := Finset.card_union_add_card_inter T ({0} : Finset F)
  rw [Finset.card_singleton] at k
  have left : 0 < ((T ∪ {0})ᶜ).card := by
    rw [Finset.card_compl,show Fintype.card F = 11 from ZMod.card 11]
    apply Nat.sub_pos_of_lt
    have upper : (T ∪ {0}).card ≤ T.card + 1 := (Nat.le_add_right _ _).trans k.le
    exact lt_of_le_of_lt (upper.trans (Nat.add_le_add_right small 1)) (by decide : 8+1 < 11)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp left
  have out := Finset.mem_compl.mp hy
  exact ⟨y,fun eqn => out (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr eqn))),
    fun ht => out (Finset.mem_union.mpr (Or.inl ht))⟩

theorem enlarge (f : F → ℂ) (T : Finset F) (y : F)
    (fresh : y ∉ T) (closed : ∀ a ∈ T, ∀ b, f b = f a → b ∈ T) :
    (T ∪ cell f y).card = T.card + (cell f y).card ∧
    ∀ a ∈ T ∪ cell f y, ∀ b, f b = f a → b ∈ T ∪ cell f y := by
  have dis : T ∩ cell f y = ∅ := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      obtain ⟨old,hit⟩ := Finset.mem_inter.mp ha
      exact (fresh (closed a old y ((same f y a).mp hit).symm)).elim
    · simp
  have e := Finset.card_union_add_card_inter T (cell f y)
  rw [dis,Finset.card_empty,add_zero] at e
  refine ⟨e,?_⟩
  intro a ha b hb
  rcases Finset.mem_union.mp ha with old | hit
  · exact Finset.mem_union.mpr (Or.inl (closed a old b hb))
  · exact Finset.mem_union.mpr (Or.inr ((same f y b).mpr (hb.trans ((same f y a).mp hit))))

theorem no_three {f : F → ℂ} {H : Finset F} {s t : F}
    (sc : Scales f) (st : s ≠ t) (size : H.card = 3)
    (read : ∀ l, l ∈ H ↔ f (s-l) = f (t-l)) : False := by
  have four := cell_four sc st size read
  have c := four 1 (by decide)
  have closed : ∀ a ∈ cell f 1, ∀ b, f b = f a → b ∈ cell f 1 :=
    fun a ha b hb => (same f 1 b).mpr (hb.trans ((same f 1 a).mp ha))
  obtain ⟨y,ny,hy⟩ := next_cell (cell f 1) (by rw [c]; decide)
  obtain ⟨e,cl⟩ := enlarge f _ y hy closed
  have cy := four y ny
  obtain ⟨z,nz,hz⟩ := next_cell (cell f 1 ∪ cell f y) (by rw [e,c,cy])
  have d := (enlarge f _ z hz cl).1
  have cz := four z nz
  have cap := Finset.card_le_univ ((cell f 1 ∪ cell f y) ∪ cell f z)
  rw [show Fintype.card F = 11 from ZMod.card 11] at cap
  rw [d,e,c,cy,cz] at cap
  exact (by decide : ¬ (4+4+4:ℕ) ≤ 11) cap

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
end
