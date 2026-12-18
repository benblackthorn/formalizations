module

public import ConductorDescent.Applications.ScalarChain

/-!
# Distinct records and retained matches

Equal records have equal states and therefore the same
retention bit. Opposite sides with the same state must have
the retention bit set.
-/

public section

namespace ConductorDescent.Pentagon.Scalar

variable {p n i j : ℕ} {xs ws : List ℕ} {f : ℕ → ℕ}

private theorem unmarked (hm : state p (entry ws i) ≠ 2) :
    entry ws i < capacity ∧ state p (entry ws i) = side p (record ws i) := by
  have he : entry ws i < capacity := by
    by_contra hn
    exact hm (ite_eq_right hn)
  rw [state, ite_eq_left he, record, Nat.mod_eq_of_lt he]
  exact ⟨he,rfl⟩

private theorem high (hm : state p (entry ws i) = 2) : capacity ≤ entry ws i := by
  by_contra! hn
  rw [state, ite_eq_left hn, side] at hm
  split at hm <;> contradiction

private theorem equal (h : steps p n xs (stamp f ws) = true) (hi : i < n) (hj : j < n)
    (he : record ws i = record ws j) : stamp f ws i = stamp f ws j := by
  have hu := uniform h hi hj (congrArg f he)
  rw [stamp_eq, stamp_eq, he]
  by_cases hm : state p (entry ws i) = 2
  · have h₁ := high hm
    have h₂ := high (hu.symm.trans hm)
    have h₃ := entry_lt ws i
    have h₄ := entry_lt ws j
    unfold record at he
    unfold capacity at he h₁ h₂
    unfold base at h₃ h₄
    omega
  rw [record, record, Nat.mod_eq_of_lt (unmarked hm).1,
    Nat.mod_eq_of_lt (unmarked (hu ▸ hm : state p (entry ws j) ≠ 2)).1] at he
  rw [he]

theorem distinct (h : steps p n xs (stamp f ws) = true) :
    Set.InjOn (record ws) ↑(Finset.range n) := by
  intro i hi j hj he
  have hi := Finset.mem_range.mp hi
  have hj := Finset.mem_range.mp hj
  have hh := equal h hi hj he
  rcases Nat.lt_trichotomy i j with hn | hn | hn
  · exact ((increase h hn hj).ne hh).elim
  · exact hn
  exact ((increase h hn hi).ne hh.symm).elim

theorem retained (h : steps p n xs (stamp f ws) = true)
    (hl : listed xs (stamp f ws 0) = true) (hi : i < n) (hj : j < n)
    (hm : Scan.Match (test p f) (record ws i) (record ws j)) : record ws i ∈ xs := by
  have hh : listed xs (stamp f ws i) = true := by
    cases i with
    | zero => exact hl
    | succ i =>
      have ht := from_steps h hi
      rw [advance, Bool.and_eq_true, Bool.and_eq_true] at ht
      exact ht.1.2
  apply from_listed (p := p) hh
  have hu := uniform h hi hj hm.zone
  by_contra hn
  have hs : side p (record ws i) = 1 - side p (record ws j) := hm.left
  have ht := (unmarked hn).2.symm.trans
    (hu.trans (unmarked (hu ▸ hn : state p (entry ws j) ≠ 2)).2)
  omega

end ConductorDescent.Pentagon.Scalar
