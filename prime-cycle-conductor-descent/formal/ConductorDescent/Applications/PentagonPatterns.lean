module

public import ConductorDescent.Applications.PentagonSlots
import Mathlib.Data.List.Sort

/-!
# A finite list of initial inventories

The four free labels in nondecreasing order determine every
initial stock. Repeated labels are allowed.
-/

public section

namespace ConductorDescent.Pentagon.Grid

private theorem mapped_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Unordered inventories represented by their sorted lists. -/
@[expose]
def patterns (q : ℕ) : List (List ℕ) :=
  (List.range q).flatMap fun a =>
    (List.range q).flatMap fun b =>
      (List.range q).flatMap fun c =>
        (List.range q).flatMap fun d =>
          if a ≤ b ∧ b ≤ c ∧ c ≤ d then [[a,b,c,d]] else []

theorem free_labels {q : ℕ} [NeZero q] {s : Stock q} (h : Entire s) (hs : ∑ d, s d = 24) :
    ∃ l ∈ patterns q, l.length = 4 ∧ ∀ d < q, l.count d = s d := by
  let xs := (List.range q).flatMap (fun i : ℕ => List.replicate (s i) i)
  let ys := xs.mergeSort (fun x y => decide (x ≤ y))
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have hl : ys.length = 4 := by
    rw [hp.length_eq]
    simp only [xs, List.length_flatMap, List.length_replicate, mapped_sum, four_slots h hs]
  refine ⟨ys, ?_, hl, ?_⟩
  · have ho : ys.Pairwise (· ≤ ·) := List.sortedLE_mergeSort.pairwise
    have hm (x : ℕ) (hx : x ∈ ys) : x < q := by
      obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hx)
      rwa [(List.mem_replicate.mp hu).2, ← List.mem_range]
    obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp hl
    rw [he] at ho hm ⊢
    simp [List.pairwise_cons] at ho hm
    simp only [patterns, List.mem_flatMap, List.mem_range]
    refine ⟨a, hm.1, b, hm.2.1, c, hm.2.2.1, d, hm.2.2.2, ?_⟩
    simp [ho]
  intro d hd
  rw [hp.count_eq]
  simp only [xs, List.count_flatMap, Function.comp_def, List.count_replicate, beq_iff_eq,
    mapped_sum, Finset.sum_ite_eq', Finset.mem_range, hd, ite_true]

end ConductorDescent.Pentagon.Grid
