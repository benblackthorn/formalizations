module

public import Cyc22PlaneBranch
public import Cyc22PlaneRim

/-! Three independently optional borders and eight interior copies. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

/-- The interior labels remain separate even for coincident readings. -/
@[expose] def copies : List Ticket :=
  [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7]

/-- Border-first order only records which of the three border labels are retained. -/
@[expose] def deck : List Ticket := Sum.inl 0 :: Sum.inl 1 :: Sum.inl 2 :: copies

theorem full_deck : deck.Nodup ∧ deck.toFinset = Finset.univ := by
  refine ⟨by decide, ?_⟩
  ext x
  cases x with
  | inl i => fin_cases i <;> simp [deck, copies]
  | inr i => fin_cases i <;> simp [deck, copies]

theorem full_card (v : Ticket → Point) :
    (ticketPlanes v).card = branches v deck [] 5 := by
  rw [branches_exact v deck [] 5 full_deck.1 rfl, full_deck.2]
  refine congrArg Finset.card ?_
  ext s
  simp only [ticket_mem, packet_mem, List.toFinset_nil, Finset.empty_union,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem full_rim {v : Ticket → Point} (hv : v = cycleCloud ∨ v = sourceCloud) :
    branches v copies [Sum.inl 2, Sum.inl 1, Sum.inl 0] 2 = 0 := by
  rw [branches_exact v copies [Sum.inl 2, Sum.inl 1, Sum.inl 0] 2 (by decide) rfl]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, hp⟩ := packet_mem.mp hs
  obtain ⟨hi, size⟩ := Finset.mem_powersetCard.mp hs
  have heq : ([Sum.inl 2, Sum.inl 1, Sum.inl 0] : List Ticket).toFinset = rim := by decide
  rw [heq] at hp
  have dis : Disjoint rim s := by
    apply Finset.disjoint_left.mpr
    intro i hr h
    have h' := hi h
    cases i with
    | inl j => simp [copies] at h'
    | inr j => simp [rim] at hr
  have five : (rim ∪ s).card = 5 := by
    rw [Finset.card_union_of_disjoint dis, size, show rim.card = 3 by decide]
  have hp' : rim ∪ s ∈ ticketPlanes v := ticket_mem.mpr ⟨five, hp⟩
  have cases' : rim ∪ s ∈ ticketPlanes cycleCloud ∨ rim ∪ s ∈ ticketPlanes sourceCloud := by
    rcases hv with rfl | rfl
    · exact Or.inl hp'
    · exact Or.inr hp'
  exact not_all_borders cases' (fun _ hx => Finset.mem_union.mpr (Or.inl hx))

/-- The eight labelled branches in order ∅, 3, 2, 23, 1, 13, 12, 123. -/
theorem rim_cases (v : Ticket → Point) :
    (ticketPlanes v).card =
      ((branches v copies [] 5 + branches v copies [Sum.inl 2] 4) +
        (branches v copies [Sum.inl 1] 4 +
          branches v copies [Sum.inl 2, Sum.inl 1] 3)) +
      ((branches v copies [Sum.inl 0] 4 +
          branches v copies [Sum.inl 2, Sum.inl 0] 3) +
        (branches v copies [Sum.inl 1, Sum.inl 0] 3 +
          branches v copies [Sum.inl 2, Sum.inl 1, Sum.inl 0] 2)) := by
  rw [full_card]
  rfl

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
