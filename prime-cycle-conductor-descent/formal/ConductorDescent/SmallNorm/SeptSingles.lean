module

public import ConductorDescent.SmallNorm.SeptSparse

/-!
# Single-edge contributions

For each nonzero discrepancy, count the unordered edges that
can produce it alone. For distinct complementary principal keys,
the test allows two such edges on at most one side.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Finset

variable {s : Verdict} {v p m l k r : ℕ} {i : Fin 6}

/-- Edges giving the specified discrepancy in some direction and phase. -/
@[expose]
def hits (p v : ℕ) := univ.filter (fun i : Fin 6 => occurs p v i)

private theorem hit : i ∈ hits p v ↔ ∃ j : Fin 6, value p i j = v := by
  simp [hits, occurs, Fin.exists_fin_succ, or_assoc]

private theorem card_hits (p v : ℕ) : (hits p v).card = copies p v := by
  have bit (b : Bool) : (if b then 1 else 0 : ℕ) = b.toNat := by cases b <;> rfl
  rw [hits, card_filter]
  simp [Fin.sum_univ_succ, bit, copies, add_assoc]

theorem hits_of_single (h : Found m l false) (one : (support l).card = 1)
    (eq : cross (gather p l) = v) : support l ⊆ hits p v := by
  obtain ⟨i, j, same, rfl⟩ := (few_edges h).2 one
  rw [same, singleton_subset_iff, hit]
  exact ⟨j, eq⟩

theorem hits_bound (test : singleTest s p = true) (ne : v ≠ blank) :
    (hits p v).card ≤ allowance s (principal (loops p)) v := by
  by_cases h : hits p v = ∅
  · simp [h]
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h
  obtain ⟨j, hj⟩ := hit.mp hi
  have t := allBefore_get (allBefore_get test i.isLt) j.isLt
  rw [card_hits]
  simpa only [hj, Bool.or_eq_true, beq_iff_eq, ne, false_or, decide_eq_true_eq] using t

theorem one_allowed (s : Verdict) (k v : ℕ) : 1 ≤ allowance s k v := by
  unfold allowance
  split <;> decide

theorem allowances (sum : k + r = top) (ne : k ≠ top - k) (s : Verdict) (v : ℕ) :
    allowance s k v + allowance s r v ≤ 3 := by
  have x : top - k = r := by omega
  have y : top - r = k := by omega
  simp only [allowance, side, x, y, min_comm r k]
  split_ifs <;> omega

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
