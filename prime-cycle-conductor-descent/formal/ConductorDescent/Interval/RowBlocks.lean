module

public import ConductorDescent.Boundary.Splitting
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Interval.Realization

/-!
# Two cycle lengths in one completed row

Match the two cycles to the completed row before deleting the
attached position. The two parts of the original row are disjoint.
Each has distinct letters and a common value of the indicated power.
-/

public section

namespace ConductorDescent.Interval

open Boundary

open Finset
open scoped Classical

universe u

/-- A part of a single rotated q-cycle, indexed by actual sites. -/
@[expose]
def Block {G : Type u} (A : G → ℂ) (q : ℕ) (S : Finset G) : Prop :=
  Set.InjOn A ↑S ∧ ∀ x ∈ S, ∀ y ∈ S, A x ^ q = A y ^ q

variable {k q r : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {a b : ℂ}

theorem combined (q r : ℕ) (a b : ℂ) :
    rowBag (Sum.elim (fun i : Fin q => a * root q ^ i.val)
      (fun j : Fin r => b * root r ^ j.val)) = cycleBag q a + cycleBag r b := by
  ext z
  rw [Multiset.count_add, cycleBag, cycleBag, count_rowBag, count_rowBag, count_rowBag]
  simp only [occurrences, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem completed_blocks (hk : k ≠ 0) (qp : q.Prime) (rp : r.Prime)
    (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag (completedRow A) = cycleBag q a + cycleBag r b) :
    ∃ S T : Finset G, Disjoint S T ∧ S.card + T.card = Fintype.card G ∧
      q ≤ S.card + 1 ∧ r ≤ T.card + 1 ∧ Block A q S ∧ Block A r T := by
  obtain ⟨e, he⟩ := match_bags (eq.trans (combined q r a b).symm)
  let S := univ.filter fun x => (e (some x)).isLeft
  let T := univ.filter fun x => ¬ (e (some x)).isLeft
  have all : S.card + T.card = Fintype.card G := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not _
  have len := Fintype.card_congr e
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at len
  have first : (if (e none).isLeft then 1 else 0) + S.card = q := by
    have total := Equiv.sum_comp e (fun i => if i.isLeft then (1 : ℕ) else 0)
    rw [Fintype.sum_option, Fintype.sum_sum_type] at total
    dsimp only [S]
    rw [card_filter]
    simpa only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero] using total
  have dis : Disjoint S T := disjoint_left.mpr fun _ l r =>
    (mem_filter.mp r).2 (mem_filter.mp l).2
  refine ⟨S, T, dis, all, by split at first <;> omega, by split at first <;> omega, ?_, ?_⟩
  · have pos (x) (hx : x ∈ S) : ∃ i : Fin q, e (some x) = .inl i ∧
        a * root q ^ i.val = A x := by
      have h := (mem_filter.mp hx).2
      have value := he (some x)
      cases pos : e (some x) with
      | inl i => exact ⟨i, rfl, by rw [pos] at value; exact value⟩
      | inr j => simp [pos] at h
    constructor
    · intro x hx y hy h
      obtain ⟨i, l, u⟩ := pos _ hx
      obtain ⟨j, r, v⟩ := pos _ hy
      have ij := cycle_entry_injective qp (letter_ne_zero hk ha) (u.trans (h.trans v.symm))
      exact Option.some.inj (e.injective (by rw [l, r, ij]))
    · intro x hx y hy
      obtain ⟨i, _, u⟩ := pos _ hx
      obtain ⟨j, _, v⟩ := pos _ hy
      rw [← u, ← v, cycle_entry_power _ _ _ qp.pos, cycle_entry_power _ _ _ qp.pos]
  · have pos (x) (hx : x ∈ T) : ∃ j : Fin r, e (some x) = .inr j ∧
        b * root r ^ j.val = A x := by
      have h := (mem_filter.mp hx).2
      have value := he (some x)
      cases pos : e (some x) with
      | inl i => simp [pos] at h
      | inr j => exact ⟨j, rfl, by rw [pos] at value; exact value⟩
    constructor
    · intro x hx y hy h
      obtain ⟨i, l, u⟩ := pos _ hx
      obtain ⟨j, r, v⟩ := pos _ hy
      have ij := cycle_entry_injective rp (letter_ne_zero hk hb) (u.trans (h.trans v.symm))
      exact Option.some.inj (e.injective (by rw [l, r, ij]))
    · intro x hx y hy
      obtain ⟨i, _, u⟩ := pos _ hx
      obtain ⟨j, _, v⟩ := pos _ hy
      rw [← u, ← v, cycle_entry_power _ _ _ rp.pos, cycle_entry_power _ _ _ rp.pos]

end ConductorDescent.Interval
