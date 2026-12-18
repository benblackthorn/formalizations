module

public import ConductorDescent.NineMotion.FoldLayout
public import ConductorDescent.NineMotion.BalancedRow

/-!
# Completeness of weight assignments

The search tests every positive assignment of the six slots.
Moving the origin by an odd amount exchanges the two parities,
which preserves the condition that each has weight three.
-/

public section

namespace ConductorDescent.NineMotion.Fold

open Motion HeightFactors Finset

variable {L : List ℕ} {U : Heights} {a : ℤ} {A : CyclicTime 29 → ℂ}

private theorem enough {f : ℕ → ℕ} (h : ∀ i ∈ L, 0 < f i) :
    L.length ≤ (L.map f).sum := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons i L ih =>
    have hi := h i List.mem_cons_self
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem assign {n : ℕ} {f : ℕ → ℕ} (h : L.Nodup)
    (hp : ∀ i ∈ L, 0 < f i) (hs : (L.map f).sum = n) :
    ∃ g ∈ assignments L n, ∀ i ∈ L, g i = f i := by
  induction L generalizing n with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hs
    subst n
    exact ⟨fun _ => 0, by simp [assignments], by simp⟩
  | cons i L ih =>
    have hi := hp i List.mem_cons_self
    have hl : ∀ j ∈ L, 0 < f j := fun j hj => hp j (List.mem_cons_of_mem _ hj)
    have := enough hl
    rw [List.map_cons, List.sum_cons] at hs
    obtain ⟨_, ht⟩ := List.nodup_cons.mp h
    obtain ⟨g, hg, he⟩ := ih ht hl (n := n - (f i - 1 + 1)) (by omega)
    let k := f i - 1
    have hk : k ∈ List.range (n - L.length) := List.mem_range.mpr (by unfold k; omega)
    refine ⟨fun j => if j = i then k + 1 else g j, ?_, ?_⟩
    · rw [assignments]
      exact List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
    intro j hj
    change (if j = i then k + 1 else g j) = f j
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      unfold k
      omega
    rw [ite_eq_right hji]
    exact he j ((List.mem_cons.mp hj).resolve_left hji)

theorem Layout.assignments_exist (h : Layout L U a)
    (hp : Partition 6 (completedRow A) (completed U)) (hz : ∃ i, U i = 0) :
    ∃ f ∈ assignments L 6, ∀ i ∈ L, f i = weight U (a + i) :=
  assign (f := fun i => weight U (a + i)) h.distinct
    (fun i hi => weight_pos hp ((h.at_level i).mp hi))
    ((h.total (weight U)).trans (six_weights hp hz))

private theorem split_sum (U : Heights) :
    (∑ d ∈ levels U, if d % 2 = 1 then weight U d else 0) +
      (∑ d ∈ levels U, if d % 2 = 0 then weight U d else 0) =
      ∑ d ∈ levels U, weight U d := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> omega

theorem Layout.half_of_balanced (h : Layout L U a)
    (hp : Partition 6 (completedRow A) (completed U)) (hz : ∃ i, U i = 0)
    {f : ℕ → ℕ} (he : ∀ i ∈ L, f i = weight U (a + i))
    (hb : Balanced U) : half L f = true := by
  have hs := split_sum U
  rw [six_weights hp hz] at hs
  unfold Balanced at hb
  rw [sum_filter] at hb
  have ht : (∑ d ∈ levels U, if (d - a) % 2 = 1 then weight U d else 0) = 3 := by
    by_cases ha : a % 2 = 0
    · rw [← hb]
      exact sum_congr rfl fun _ _ => by split_ifs <;> omega
    have he' : (∑ d ∈ levels U, if d % 2 = 0 then weight U d else 0) = 3 := by omega
    rw [← he']
    exact sum_congr rfl fun _ _ => by split_ifs <;> omega
  let P (i : ℕ) := i % 2 == 1
  have he' : ((L.filter P).map f).sum =
      (L.map fun i : ℕ => if (a + i - a) % 2 = 1 then weight U (a + i) else 0).sum := by
    rw [← List.sum_toFinset _ (h.distinct.filter _), ← List.sum_toFinset _ h.distinct]
    have he'' : (L.filter P).toFinset = L.toFinset.filter fun i => P i := by
      ext i
      simp
    rw [he'', sum_filter]
    apply sum_congr rfl
    intro i hi
    rw [he i (List.mem_toFinset.mp hi)]
    simp only [P, beq_iff_eq]
    split_ifs <;> omega
  unfold half
  rw [beq_iff_eq, he']
  exact (h.total (fun d => if (d - a) % 2 = 1 then weight U d else 0)).trans ht

end ConductorDescent.NineMotion.Fold
