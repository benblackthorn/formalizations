module

public import ConductorDescent.Statements.SquareMinors
public import ConductorDescent.Further.Matrix.Factors

/-!
# Restriction to the columns of a minor

A mixed row costs one incidence on each side even if some of its
endpoints disappear after restriction. Rows are classified before
choosing the columns.
-/

public section

namespace ConductorDescent.Comparison

open Further.Minors Matrix
open scoped Classical

variable {h t : ℕ} {ι : Type} [Fintype ι] {M : Comparisons h t}
  {J : Fin t ↪ Bool × Fin h}

private theorem point (K : ι ↪ Bool × Fin h) (v : Bool × Fin h) :
    ∃ a : Option ι, ∀ x, (fun j => if v = K j then (1 : ℤ) else 0) ⬝ᵥ x = a.elim 0 x := by
  by_cases hv : ∃ i, K i = v
  · obtain ⟨i, rfl⟩ := hv
    have eq : (fun j => if K i = K j then (1 : ℤ) else 0) = Pi.single i 1 := by
      ext j
      simp [K.injective.eq_iff, Pi.single_apply, eq_comm]
    exact ⟨some i, fun x => by rw [eq, single_dotProduct]; simp⟩
  push Not at hv
  exact ⟨none, fun x => by simp [fun i => (hv i).symm]⟩

private def sideEntry (K : ι ↪ Bool × Fin h) (e : Incidence h) : ι → ℤ :=
  fun j => incidenceValue (fun b i => if (b, i) = K j then 1 else 0) e

private theorem sideEntry_edge (K : ι ↪ Bool × Fin h) (e : Incidence h) :
    Edge (sideEntry K e) := by
  obtain ⟨a, f⟩ := point K (e.1, e.2.1)
  obtain ⟨b, g⟩ := point K (e.1, e.2.2)
  have eq : sideEntry K e = (fun j => if (e.1, e.2.1) = K j then (1 : ℤ) else 0)
      - (fun j => if (e.1, e.2.2) = K j then 1 else 0) := rfl
  exact ⟨a, b, fun x => by rw [eq, sub_dotProduct, f, g]⟩

omit [Fintype ι] in
private theorem sideEntry_zero {b : Bool} {K : ι ↪ Bool × Fin h} {e : Incidence h}
    (block : ∀ j, (K j).1 = b) (off : e.1 ≠ b) : sideEntry K e = 0 := by
  have ne (i) (j) : (e.1, i) ≠ K j := by
    intro eq
    exact off ((congrArg Prod.fst eq).trans (block j))
  funext j
  simp [sideEntry, incidenceValue, ne]

variable [NeZero h]

theorem restricted_cost (v : Incidence h × Incidence h) (b : Bool) (K : ι ↪ Bool × Fin h)
    (block : ∀ j, (K j).1 = b) (free : ∀ j, (K j).2 ≠ 0)
    (mark : Prop) (pure : Uses v b → ¬Uses v (!b) → mark) :
    RowCost mark (fun j => entry v (K j)) := by
  by_cases uses : Uses v b
  · have h1 := sideEntry_edge K v.1
    have h2 := (sideEntry_edge K v.2).neg
    change RowCost mark (sideEntry K v.1 - sideEntry K v.2)
    by_cases s : v.1.1 = b
    · by_cases t : v.2.1 = b
      · have no : ¬Uses v (!b) := by
          rintro ⟨i, _, ne⟩
          exact ne (by simp [entry, incidenceValue, s, t])
        exact .inr ⟨pure uses no, _, _, h1, h2, sub_eq_add_neg _ _⟩
      rw [sideEntry_zero block t, sub_zero]
      exact .inl h1
    rw [sideEntry_zero block s, zero_sub]
    exact .inl h2
  have zero (j) : entry v (K j) = 0 := by
    by_contra nz
    exact uses ⟨_, free j, by rw [← block j]; exact nz⟩
  rw [show (fun j => entry v (K j)) = 0 from funext zero]
  exact .inl edge_zero

private theorem used_here {u v : Incidence h} (off : u.1 ≠ v.1)
    (diff : u.2.1 ≠ u.2.2) : Uses (u, v) u.1 := by
  by_cases nz : u.2.1 = 0
  · exact ⟨_, nz ▸ diff.symm, by simp [entry, incidenceValue, diff, off.symm]⟩
  exact ⟨_, nz, by simp [entry, incidenceValue, diff.symm, off.symm]⟩

theorem some_cross (cross : HasCross M) : 1 ≤ crossRows M := by
  obtain ⟨i, neq, first, second⟩ := cross
  have left := used_here neq first
  obtain ⟨j, nz, ne⟩ := used_here neq.symm second
  have right : Uses (M i) (M i).2.1 := by
    refine ⟨j, nz, ?_⟩
    simp only [entry, sub_ne_zero] at ne ⊢
    exact ne.symm
  have diff : (M i).1.1 = false ∧ (M i).2.1 = true ∨
      (M i).1.1 = true ∧ (M i).2.1 = false := by
    revert neq
    cases (M i).1.1 <;> cases (M i).2.1 <;> simp
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases diff with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at left <;> rw [b] at right <;> tauto⟩⟩

end ConductorDescent.Comparison
