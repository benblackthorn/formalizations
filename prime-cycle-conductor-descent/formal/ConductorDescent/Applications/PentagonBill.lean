module

public import ConductorDescent.Applications.PentagonFiber
public import ConductorDescent.Applications.PentagonAdvance

/-!
# An upper bound for an entire stage

Sum the estimates over all parent indices. Equality with the
number of distinct rows in the checked windows then implies
that no admissible code was missed.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


variable {s : Stage} {lo hi n : ℕ} {xs : List ℕ}

private theorem bill_eq (s : Stage) (rs : List ℕ) :
    bill s rs = ∑ i ∈ Finset.range rs.length, price s (rs.getD i 0) := by
  induction rs with
  | nil => simp [bill]
  | cons r rs ih =>
    rw [bill, ih, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

private theorem regular (h : check s n = true) {i : ℕ} (hi : i < s.parents.length) :
    Regular s (s.parents.getD i 0) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  have hm : s.parents.getD i 0 ∈ s.parents := by
    rw [List.getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  exact h.1 _ hm

theorem upper (b : s.Basis) (h : check s n = true) :
    ∃ S : Finset ℕ, S.card ≤ n ∧ ∀ x, s.Admits x → x ∈ S := by
  classical
  let S := (Finset.range (2^s.length)).filter s.Admits
  have admits (x) (hx : x ∈ S) : s.Admits x := (Finset.mem_filter.mp hx).2
  have he := Finset.sum_card_fiberwise_eq_card_filter S (Finset.range s.parents.length) s.index
  rw [Finset.filter_true_of_mem (fun x hx => Finset.mem_range.mpr (admits x hx).listed)] at he
  refine ⟨S, ?_, fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.small, hx⟩⟩
  have hc := h
  rw [check, Bool.and_eq_true] at hc
  have hb : bill s s.parents ≤ n := of_decide_eq_true hc.2
  rw [bill_eq] at hb
  rw [← he]
  refine le_trans (Finset.sum_le_sum ?_) hb
  intro i hi
  apply fiber b _ (regular h (Finset.mem_range.mp hi))
  intro x hx
  exact ⟨admits x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

theorem complete (b : s.Basis) (hs : s.parents.length ≤ 2^address)
    (hw : Scan.Window s.test lo hi n xs) (h : check s n = true) : s.Verified xs :=
  Stage.verified b hs hw (upper b h)

end ConductorDescent.Pentagon.Count
