module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Interval.Upper.Bounds

/-!
# Comparing the first block to any other block

A single criterion suffices for both signs. With a negative sum
choose the block containing the added one first. With a positive
sum, remove the singleton and choose any full block.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- Every first block, possibly missing one entry, has the same underlying
prime length as each occurrence-disjoint full block. -/
@[expose]
def Regular (k : ℕ) (A : G → ℂ) : Prop :=
  ∀ {q r : ℕ} {a c : ℂ} {U : Multiset ℂ}, q.Prime → q ∣ k → r.Prime → r ∣ k →
    a ∈ roots k → c ∈ roots k → U + cycleBag r c ≤ rowBag A →
    U ≤ cycleBag q a → q ≤ U.card + 1 → q = r

theorem regular_negative (b : Bounds k p G) (row : IsRow k A)
    (neg : rowSum A = -1) (reg : Regular k A) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Minus k r A := by
  have cyc := completed_cycles b.odd b.least b.hi row neg
  have one : 1 ∈ rowBag (completedRow A) := by
    rw [Interval.Assembly.completed]
    exact Multiset.mem_cons_self _ _
  obtain ⟨q, a, U, V, qp, qd, ha, eq, pick, rest⟩ := marked cyc one
  have sites : rowBag A = U + V := by
    rw [Interval.Assembly.completed, ← Multiset.singleton_add, pick, add_assoc] at eq
    exact add_left_cancel eq
  have count := congrArg Multiset.card pick
  rw [card_cycleBag, Multiset.card_add, Multiset.card_singleton] at count
  refine ⟨q, qp, qd, neg, ?_⟩
  rw [eq]
  refine LengthCycles.cons (P := (· = q)) q a qp qd ha rfl (of_unique rest ?_)
  intro r rp rd c hc sub
  exact (reg qp qd rp rd ha hc (by rw [sites]; exact add_le_add_right sub U)
    (by rw [pick]; exact le_add_self) (by omega)).symm

theorem regular_positive (b : Bounds k p G) (row : IsRow k A)
    (pos : rowSum A = 1) (reg : Regular k A) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Plus k r A := by
  obtain ⟨X, sites, cyc, len⟩ := b.positive row pos
  cases cyc with
  | nil =>
    have := b.size
    simp at len
    omega
  | @cons q a qp qd ha V rest =>
    refine ⟨q, qp, qd, pos, _, sites, LengthCycles.cons (P := (· = q)) q a qp qd ha rfl
      (of_unique rest ?_)⟩
    intro r rp rd c hc sub
    have both := add_le_add_right sub (cycleBag q a)
    exact (reg qp qd rp rd ha hc (by rw [sites]; exact both.trans le_add_self)
      le_rfl (by rw [card_cycleBag]; omega)).symm

end ConductorDescent.Interval.Upper
