module

public import ConductorDescent.Applications.PooledEdges

/-!
# Addresses of the signed labels

Adding a new positive representative puts four new locations
at the beginning. Every old address increases by four, including
the two addresses for the mark.
-/

public section

namespace ConductorDescent.Pooled

/-- Distinct labels in the positive half. -/
structure Positive (x : List ℕ) : Prop where
  nodup : x.Nodup
  bound : ∀ i ∈ x, 0 < i ∧ i ≤ 12

variable {x : List ℕ} {d i r : ℕ}

theorem Positive.tail (h : Positive (d :: x)) : Positive x :=
  ⟨(List.nodup_cons.mp h.nodup).2, fun i hi => h.bound i (List.mem_cons_of_mem d hi)⟩

theorem Positive.head (h : Positive (d :: x)) : 0 < d ∧ d ≤ 12 :=
  h.bound _ List.mem_cons_self

theorem signed_iff : i ∈ signed x ↔ i = 0 ∨ i ∈ x ∨ ∃ j ∈ x, 25 - j = i := by
  simp [signed]

theorem signed_cons : i ∈ signed (d :: x) ↔ i = d ∨ i = 25 - d ∨ i ∈ signed x := by
  simp only [signed, List.map_cons, List.mem_cons, List.mem_append]
  simp only [or_assoc, or_left_comm]

theorem Positive.signed_lt (h : Positive x) (hi : i ∈ signed x) : i < 25 := by
  rcases signed_iff.mp hi with rfl | he | ⟨j, hj, rfl⟩
  · decide
  · have := h.bound _ he
    omega
  have := h.bound _ hj
  omega

theorem Positive.min_mem (h : Positive x) (hi : i ∈ signed x) (hn : i ≠ 0) :
    min i (25 - i) ∈ x := by
  rcases signed_iff.mp hi with he | he | ⟨j, hj, rfl⟩
  · contradiction
  · have := h.bound _ he
    rwa [Nat.min_eq_left (by omega)]
  have := h.bound _ hj
  rwa [show min (25 - j) (25 - (25 - j)) = j by omega]

theorem Positive.addr_pos (h : Positive (d :: x)) (r : ℕ) : addr (d :: x) r d = 2 * r := by
  have hd := h.head
  simp [addr, show d ≠ 0 by omega, Nat.min_eq_left (show d ≤ 25 - d by omega), hd.2]

theorem Positive.addr_neg (h : Positive (d :: x)) (r : ℕ) :
    addr (d :: x) r (25 - d) = 2 * r + 1 := by
  have hd := h.head
  simp [addr, show 25 - d ≠ 0 by omega, show min (25 - d) (25 - (25 - d)) = d by omega,
    show ¬25 - d ≤ 12 by omega]

theorem Positive.addr_tail (h : Positive (d :: x)) (r : ℕ) (hi : i ∈ signed x) :
    addr (d :: x) r i = addr x r i + 4 := by
  by_cases hn : i = 0
  · simp [hn, addr]
    omega
  have he : d ≠ min i (25 - i) := fun he =>
    (List.nodup_cons.mp h.nodup).1 (he.symm ▸ h.tail.min_mem hi hn)
  simp only [addr, ite_eq_right hn, List.idxOf_cons]
  simp [he]
  omega

end ConductorDescent.Pooled
