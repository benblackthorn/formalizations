module

public import Cyc22EraseSplitMeasure

public section

/- Disjoint five-sets after translating the unique vacancy to
   zero. The two five-sets are kept separately in the proof. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace

/-- Partition of the nonzero field elements into two disjoint sets of five. -/
structure Halves (P N : Finset F) : Prop where
  pos : P.card = 5
  neg : N.card = 5
  left : 0 ∉ P
  right : 0 ∉ N
  disjoint : ∀ j ∈ P, j ∉ N
  cover : ∀ j : F, j ≠ 0 → j ∈ P ∨ j ∈ N

/-- Sum of the indicated powers over a half. -/
@[expose] def mass (P : Finset F) (k : ℕ) := ∑ j ∈ P, j^k
/-- Four successive second-order recurrence tests on the power sums. -/
@[expose] def Step (P : Finset F) (u : F) : Prop :=
  ∀ k : ℕ, k < 4 → mass P (k+2) = u * mass P (k+1)

variable {P N : Finset F}

theorem fifth_sign : ∀ x : F, x ≠ 0 → x^5 = 1 ∨ x^5 = -1 := by decide

theorem fifth_ne (card : P.card=5) (out : 0 ∉ P) : mass P 5 ≠ 0 := by
  let T := P.filter (fun j => j^5=1)
  have sub : T ⊆ P := fun _ h => (Finset.mem_filter.mp h).1
  have le := Finset.card_le_card sub
  have signs (j : F) (hj : j ∈ P) :
      j^5 = 2*(if j^5=1 then (1:F) else 0)-1 := by
    have nz : j ≠ 0 := by intro e; subst j; exact out hj
    rcases fifth_sign j nz with hit | miss
    · rw [ite_eq_left hit,hit]; ring
    · have away : j^5 ≠ 1 := fun e =>
        (show (-1:F) ≠ 1 by decide) (miss.symm.trans e)
      rw [ite_eq_right away,miss]; ring
  have eqn : mass P 5 = 2*(T.card:F)-5 := by
    unfold mass
    rw [Finset.sum_congr rfl signs,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_filter]
    simp [T,card]
  rw [eqn]
  have h : ∀ r : Fin 6, 2*(r.val:F) - 5 ≠ 0 := by decide
  exact h ⟨T.card,by linarith only [le,card]⟩

theorem complementary (pair : Halves P N) (k : ℕ) (low : 0 < k) (high : k ≤ 5) :
    mass P k + mass N k = 0 := by
  have exact_sum (S : Finset F) :
      mass S k = ∑ j : F, if j ∈ S then j^k else 0 := by
    have e : Finset.univ.filter (fun j : F => j ∈ S) = S := by ext; simp
    rw [← Finset.sum_filter,e]; rfl
  rw [exact_sum,exact_sum,← Finset.sum_add_distrib]
  refine Eq.trans ?_ (pow_sum k low high)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=0
  · subst j; simp [pair.left,pair.right,zero_pow (Nat.ne_of_gt low)]
  rcases pair.cover j hj with mem | mem
  · simp [mem,pair.disjoint j mem]
  · have out : j ∉ P := fun h => pair.disjoint j h mem
    simp [mem,out]

theorem erased {u : F} (card : P.card=5) (out : 0 ∉ P)
    (hit : u ∈ P) (step : Step P u) : False := by
  have sz := Finset.card_erase_add_one hit
  have away (j : F) (hj : j ∈ P.erase u) : j ≠ 0 ∧ j ≠ u := by
    obtain ⟨ne,inP⟩ := Finset.mem_erase.mp hj
    exact ⟨fun e => out (e ▸ inP),ne⟩
  have split (k : ℕ) : mass P k = u^k + mu (P.erase u) id k := by
    have h : (∑ j ∈ insert u (P.erase u), j^k) = u^k + ∑ j ∈ P.erase u, j^k := by
      rw [Finset.sum_insert (by simp)]
    rw [Finset.insert_erase hit] at h
    exact h
  refine four (P.erase u) (a := id) (fun _ _ e => e) (by linarith only [sz,card]) u away ?_
  intro k hk
  have e := step k hk
  rw [split,split,mul_add,pow_succ u (k+1),mul_comm (u^(k+1)) u] at e
  exact add_left_cancel e

theorem no_step (pair : Halves P N) (u : F) (step : Step P u) : False := by
  by_cases zero : u=0
  · have last := step 3 (by decide)
    rw [zero,zero_mul] at last
    exact fifth_ne pair.pos pair.left last
  rcases pair.cover u zero with p | n
  · exact erased pair.pos pair.left p step
  have neg (k : ℕ) (lo : 0 < k) (hi : k ≤ 5) : mass N k = -mass P k := by
    have h := complementary pair k lo hi
    calc
      _ = mass P k + mass N k - mass P k := by ring
      _ = _ := by rw [h,zero_sub]
  refine erased pair.neg pair.right n ?_
  intro k hk
  have k₁ : k+1 ≤ 4 := hk
  rw [neg (k+2) (Nat.succ_pos _) (Nat.succ_le_succ k₁),
    neg (k+1) (Nat.succ_pos _) (Nat.le_trans k₁ (by decide)),step k hk]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
