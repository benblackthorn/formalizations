module

public import ConductorDescent.Further.Matrix.Classify
public import ConductorDescent.Further.Matrix.Complete
public import ConductorDescent.Further.Matrix.Partition

/-!
# Pure and mixed rows of a completion

Adjoining coordinate vectors introduces only incidences, and no new
mixed rows. A mixed row uses one oriented edge in each block.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {l n : ℕ} {M : Comparisons (l+1) n} {A : Matrix (Slots l) (Slots l) ℤ}


/-- Each block uses at most two incidences, and a row meeting both blocks uses one in each. -/
structure Sides (v : Slots l → ℤ) : Prop where
  left : RowCost True (v ∘ Sum.inl)
  right : RowCost True (v ∘ Sum.inr)
  left_of_right : v ∘ Sum.inr ≠ 0 → Edge (v ∘ Sum.inl)
  right_of_left : v ∘ Sum.inl ≠ 0 → Edge (v ∘ Sum.inr)

theorem sides_unit (i : Slots l) : Sides (Pi.single i 1) := by
  suffices Edge (Pi.single i (1 : ℤ) ∘ Sum.inl) ∧ Edge (Pi.single i (1 : ℤ) ∘ Sum.inr) from
    ⟨.inl this.1, .inl this.2, fun _ => this.1, fun _ => this.2⟩
  cases i with
  | inl j =>
    have lft : Pi.single (Sum.inl (β := Fin l) j) (1 : ℤ) ∘ Sum.inl = Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    have rgt : Pi.single (Sum.inl (β := Fin l) j) (1 : ℤ) ∘ Sum.inr = 0 := by
      funext k
      simp
    rw [lft, rgt]
    exact ⟨edge_single j, edge_zero⟩
  | inr j =>
    have lft : Pi.single (Sum.inr (α := Fin l) j) (1 : ℤ) ∘ Sum.inl = 0 := by
      funext k
      simp
    have rgt : Pi.single (Sum.inr (α := Fin l) j) (1 : ℤ) ∘ Sum.inr = Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    rw [lft, rgt]
    exact ⟨edge_zero, edge_single j⟩

theorem Full.sides (h : Full (row M) A) (i : Slots l) : Sides (A i) := by
  rcases h.rows i with ⟨j, hj⟩ | ⟨he, _⟩
  · rw [hj]
    exact ⟨part_cost M _ j, part_cost M _ j, part_edge M j (by decide : false ≠ true),
      part_edge M j (by decide : true ≠ false)⟩
  rw [he]
  exact sides_unit i

theorem Full.cut (h : Full (row M) A) {j : Fin n} {k : Slots l}
    (fixed : A k = row M j) (lft : part M false j ≠ 0) (rgt : part M true j ≠ 0) :
    ∃ s c, Cut A s c ∧ 1 ≤ c.card := by
  let s := Finset.univ.filter fun i => A i ∘ Sum.inr = 0
  let c := Finset.univ.filter fun i => A i ∘ Sum.inl ≠ 0 ∧ A i ∘ Sum.inr ≠ 0
  have left (i : Slots l) : i ∈ s ↔ A i ∘ Sum.inr = 0 := by simp [s]
  have mix (i : Slots l) : i ∈ c ↔ A i ∘ Sum.inl ≠ 0 ∧ A i ∘ Sum.inr ≠ 0 := by simp [c]
  have both (i : Slots l) : i ∉ s ∪ c → A i ∘ Sum.inl = 0 := by
    rw [Finset.mem_union, left, mix]
    tauto
  refine ⟨s, c, ⟨Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i hc hs => ((mix i).mp hc).2 ((left i).mp hs)
  · exact fun i hi j => congrFun (both i hi) j
  · exact fun i hi j => congrFun ((left i).mp hi) j
  · intro i
    by_cases t : i ∈ s
    · simpa only [t] using (h.sides i).left
    exact .inl ((h.sides i).left_of_right (mt (left i).mpr t))
  · intro i
    by_cases t : i ∈ (s ∪ c)ᶜ
    · simpa only [t] using (h.sides i).right
    refine .inl ?_
    by_cases hs : i ∈ s
    · rw [(left i).mp hs]
      exact edge_zero
    exact (h.sides i).right_of_left ((mix i).mp
      ((Finset.mem_union.mp (Finset.notMem_compl.mp t)).resolve_left hs)).1
  · apply Finset.card_pos.mpr
    exact ⟨k, (mix k).mpr (by rw [fixed]; exact ⟨lft, rgt⟩)⟩

end ConductorDescent.Further.Minors
