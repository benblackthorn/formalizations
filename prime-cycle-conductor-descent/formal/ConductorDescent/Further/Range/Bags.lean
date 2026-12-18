module

public import ConductorDescent.Applications.LengthCycles
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Interval.Realization

/-!
# Reading a prime-cycle partition

Choose the cycle carrying the extra occurrence of one. Turn an
unrestricted partition into one of a given length if all possible
constituents have that length.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

/-- Record a uniform prime-cycle decomposition. -/
abbrev Uniform (k q : ℕ) (X : Multiset ℂ) := LengthCycles k (· = q) X

theorem of_unique (cyc : Cycles k X)
    (only : ∀ r, r.Prime → r ∣ k → ∀ a ∈ roots k, cycleBag r a ≤ X → r = q) :
    Uniform k q X := by
  induction cyc with
  | nil => exact .nil
  | cons r a rp dv ha _ ih =>
    refine .cons r a rp dv ha (only r rp dv a ha le_self_add) (ih ?_)
    exact fun t tp td b hb sub => only t tp td b hb (sub.trans le_add_self)

/-- Remove the cycle containing a specified occurrence. -/
theorem marked (cyc : Cycles k X) {z : ℂ} (mem : z ∈ X) :
    ∃ q a U V, Nat.Prime q ∧ q ∣ k ∧ a ∈ roots k ∧
      X = cycleBag q a + V ∧ cycleBag q a = {z} + U ∧ Cycles k V := by
  induction cyc with
  | nil => simp at mem
  | @cons r b rp dv hb Y cy ih =>
    rcases Multiset.mem_add.mp mem with l | m
    · obtain ⟨U, eq⟩ := exists_add_of_le (Multiset.singleton_le.mpr l)
      exact ⟨r, b, U, Y, rp, dv, hb, rfl, eq, cy⟩
    obtain ⟨q, a, U, V, qp, qd, ha, eq, pick, tail⟩ := ih m
    exact ⟨q, a, U, cycleBag r b + V, qp, qd, ha, by rw [eq, add_left_comm], pick,
      .cons r b rp dv hb tail⟩

theorem multipliers (cyc : Uniform k q X) :
    ∃ j : ℕ, X.card = j * q ∧ ∃ a : Fin j → ℂ, (∀ i, a i ∈ roots k) ∧
      X = ∑ i, cycleBag q (a i) := by
  induction cyc with
  | nil => exact ⟨0, by simp, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | cons r a _ _ ha hr _ ih =>
    obtain ⟨j, len, b, hb, eq⟩ := ih
    refine ⟨j + 1, ?_, Fin.cons a b, ?_, ?_⟩
    · rw [Multiset.card_add, card_cycleBag, hr, len, Nat.succ_mul, add_comm]
    · intro i
      refine Fin.cases ha (fun t => ?_) i
      rw [Fin.cons_succ]
      exact hb t
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hr, eq]

theorem realize [Fintype G] (hk : k ≠ 0) (qp : q.Prime)
    (cyc : Uniform k q (rowBag A)) (len : Fintype.card G = h * q) :
    SplitsIntoCycles h q A := by
  obtain ⟨j, card, a, ha, eq⟩ := multipliers cyc
  rw [card_rowBag] at card
  obtain rfl := Nat.eq_of_mul_eq_mul_right qp.pos (card.symm.trans len)
  exact realize_cycles qp.pos a (fun i => Complex.norm_eq_one_of_pow_eq_one (ha i) hk) eq


end ConductorDescent.Further.Range
