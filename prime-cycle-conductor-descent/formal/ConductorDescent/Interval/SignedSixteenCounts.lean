module

public import ConductorDescent.Interval.SignedSixteenLag
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A label occupying at least half a row

In a negative triple the heptagon produces a fifth label of
multiplicity eight or nine. The remaining multiplicities are
at most two. Count the agreements of each row over all lags.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm Digits Finset
open scoped Classical

universe u

variable {m k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {a : G → Fin 5}

/-- A label occurring at least eight times, with every other label occurring at most twice. -/
@[expose]
def Major (a : G → Fin 5) (j : Fin 5) : Prop :=
  8 ≤ (sites a j).card ∧ ∀ i, i ≠ j → (sites a i).card ≤ 2

private theorem through_five (hk : 0 < k) (pm : ¬ 5 ∣ m) {x : ℂ} (hx : x ∈ roots k)
    (e : (x ^ m) ^ 5 = 1) (i : Fin 5) : powerCount m (value i) (cycleBag 5 x) = 1 :=
  through hk (by decide) pm hx e (value_mem i)

theorem Negative.major (l : Negative k 5 7 A) (hk : 0 < k)
    (dm : 7 ∣ m) (pm : ¬ 5 ∣ m) (h : Reads m A a) :
    ∃ j, Major a j ∧ (∑ i, (sites a i).card * (sites a i).card) ≤ 94 := by
  obtain ⟨_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,eq⟩ := l
  have p := h.marked
  rw [eq] at p
  have five : Nat.Prime 5 := by decide
  have ux := p x (by simp [origin hk five hx])
  have uy := p y (by simp [origin hk five hy])
  obtain ⟨j,u⟩ := index (p z (by simp [origin hk (by decide : Nat.Prime 7) hz]))
  have pop (i : Fin 5) :
      (sites a i).card = (if i = 0 then 1 else 2) + (if i = j then 7 else 0) := by
    have f := h.marked_count i
    simp only [eq,powerCount_add,through_five hk pm hx ux,through_five hk pm hy uy,
      count_full (by decide : Nat.Prime 7) dm,u,value_inj.eq_iff,eq_comm (a := j) (b := i)] at f
    by_cases z0 : i = 0 <;> simp [z0] at f ⊢ <;> omega
  refine ⟨j,⟨?_,fun i ne => ?_⟩,?_⟩
  · rw [pop,ite_eq_left (rfl : j = j)]
    split <;> decide
  · rw [pop,ite_eq_right ne]
    split <;> decide
  simp only [pop,Fin.sum_univ_succ,univ_unique,sum_singleton]
  fin_cases j <;> decide

theorem Positive.small (l : Positive k 5 5 A) (hk : 0 < k)
    (pm : ¬ 5 ∣ m) (h : Reads m A a) :
    (∑ i, (sites a i).card * (sites a i).card) = 52 := by
  obtain ⟨_,eq,_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,rfl⟩ := l
  have p := h.extra eq
  have five : Nat.Prime 5 := by decide
  have ux := p x (by simp [origin hk five hx])
  have uy := p y (by simp [origin hk five hy])
  have uz := p z (by simp [origin hk five hz])
  simp only [h.extra_count eq,powerCount_add,through_five hk pm hx ux,through_five hk pm hy uy,
    through_five hk pm hz uz,Fin.sum_univ_succ,univ_unique,sum_singleton]
  decide

variable [Group G]

theorem all_zeros (a : G → Fin 5) :
    (∑ t, column a t 0) = ∑ i, (sites a i).card * (sites a i).card := by
  simp only [column_cuts,sub_zero]
  rw [sum_comm]
  simp only [cuts_sum]

end ConductorDescent.Interval.SignedEven
