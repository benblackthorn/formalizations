module

public import Cyc22PlaneFiveTerms

/-! The three borders cannot occur together, independently of the five-ticket counts. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

/-- All three marked tickets, regardless of the cloud. -/
@[expose] def rim : Finset Ticket := {Sum.inl 0, Sum.inl 1, Sum.inl 2}

/-- The determinant relative to the three ordered border points. -/
@[expose] def borderVolume (v : Ticket → Point) (p : Point) : ℤ :=
  bracket (offset (v (Sum.inl 1)) (v (Sum.inl 0)))
    (offset (v (Sum.inl 2)) (v (Sum.inl 0))) (offset p (v (Sum.inl 0)))

theorem border_volumes (p : Point) :
    borderVolume cycleCloud p = 3 * (p.first + p.second + p.third) ∧
    borderVolume sourceCloud p = p.first - p.second + p.third := by
  constructor
  · change bracket (offset ⟨-1, 0, 1⟩ ⟨0, 1, -1⟩)
      (offset ⟨1, -1, 0⟩ ⟨0, 1, -1⟩) (offset p ⟨0, 1, -1⟩) = _
    simp only [bracket, scalar, exterior, offset]
    ring
  · change bracket (offset ⟨-1, 0, 1⟩ ⟨0, 1, 1⟩)
      (offset ⟨-1, -1, 0⟩ ⟨0, 1, 1⟩) (offset p ⟨0, 1, 1⟩) = _
    simp only [bracket, scalar, exterior, offset]
    ring

theorem outside_border {p : Point} (h : Cube p) :
    borderVolume cycleCloud p ≠ 0 ∧ borderVolume sourceCloud p ≠ 0 := by
  rw [(border_volumes p).1, (border_volumes p).2]
  rcases h with ⟨h₁, h₂, h₃⟩
  omega

theorem some_copy {s : Finset Ticket} (h : s.card = 5) : ∃ i : Fin 8, Sum.inr i ∈ s := by
  by_contra hn
  have sub : s ⊆ rim := by
    intro x hx
    cases x with
    | inl i => fin_cases i <;> simp [rim]
    | inr i => exact False.elim (hn ⟨i, hx⟩)
  have hs := Finset.card_le_card sub
  rw [h, show rim.card = 3 by decide] at hs
  omega

theorem rim_exclusion {v : Ticket → Point} {s : Finset Ticket} (p : s ∈ ticketPlanes v)
    (outside : ∀ i : Fin 8, borderVolume v (v (Sum.inr i)) ≠ 0) : ¬ rim ⊆ s := by
  intro hr
  obtain ⟨hs, r, t, u, z, hn, he⟩ := ticket_mem.mp p
  obtain ⟨i, hi⟩ := some_copy hs
  have read (x : Ticket) (hx : x ∈ s) :
      linearAt r t u (offset (v x) (v (Sum.inl 0))) = 0 := by
    have a : z + linearAt r t u (v x) = 0 := he x hx
    have b : z + linearAt r t u (v (Sum.inl 0)) = 0 := he _ (hr (by simp [rim]))
    rw [offset_form, sub_eq_zero]
    exact add_left_cancel (a.trans b.symm)
  exact outside i (annihilated_bracket hn (read (Sum.inl 1) (hr (by simp [rim])))
    (read (Sum.inl 2) (hr (by simp [rim]))) (read (Sum.inr i) hi))

theorem not_all_borders {s : Finset Ticket}
    (h : s ∈ ticketPlanes cycleCloud ∨ s ∈ ticketPlanes sourceCloud) : ¬ rim ⊆ s := by
  rcases h with h | h
  · exact rim_exclusion h (fun i => (outside_border (copies_inside.1 i)).1)
  · exact rim_exclusion h (fun i => (outside_border (copies_inside.2 i)).2)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
