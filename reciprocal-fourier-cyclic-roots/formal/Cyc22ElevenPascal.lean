module

public import Mathlib.Algebra.Field.ZMod
public import Cyc22PrimeInterpolation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- Pascal rows separate distinct labels. Eliminate an actual column
   a by multiplying the candidate kernel function by m-a. -/
noncomputable section
namespace Cyc22.Prime11
open scoped BigOperators Classical

export Legendre.Kary.Signed.C22PrimeNewton (F)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem next_row (n k : ℕ) :
    (n.choose (k+1) : F) * ((k+1 : ℕ) : F) =
    (n.choose k : F) * ((n : F) - (k : F)) := by
  by_cases hk : k ≤ n
  · rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul, Nat.cast_sub hk]
  · have h : n < k := by exact Nat.lt_of_not_le hk
    rw [Nat.choose_eq_zero_of_lt (show n < k+1 by exact Nat.lt_succ_of_lt h),
      Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]

private theorem pivot (n k : ℕ) (a v : F) :
    (n.choose k : F) * (((n : F) - a) * v) =
    ((k : F) - a) * ((n.choose k : F) * v) +
      ((k+1 : ℕ) : F) * ((n.choose (k+1) : F) * v) := by
  calc
    _ = ((k : F) - a) * ((n.choose k : F) * v) +
      ((n.choose k : F) * ((n : F) - (k : F))) * v := by ring
    _ = _ := by rw [← next_row]; ring

theorem pascal {T : Type} [DecidableEq T] (j : T → ℕ)
    (hj : Function.Injective (fun i => (j i : F))) (s : Finset T) (v : T → F)
    (h : ∀ k < s.card, (∑ i ∈ s, ((j i).choose k : F) * v i) = 0) :
    ∀ i ∈ s, v i = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert a s ha ih =>
    let w := fun i => ((j i : F) - (j a : F)) * v i
    have hw : ∀ k < s.card, (∑ i ∈ s, ((j i).choose k : F) * w i) = 0 := by
      intro k hk
      have hh : k+1 < (insert a s).card := by
        rw [Finset.card_insert_of_notMem ha]
        exact Nat.succ_lt_succ hk
      have hk' : k < (insert a s).card := by exact Nat.lt_trans (Nat.lt_succ_self _) hh
      calc
        _ = ∑ i ∈ insert a s, ((j i).choose k : F) * w i := by
          rw [Finset.sum_insert ha]
          simp only [w,sub_self,zero_mul,mul_zero,zero_add]
        _ = ((k : F) - (j a : F)) * (∑ i ∈ insert a s, ((j i).choose k : F) * v i) +
            ((k+1 : ℕ) : F) * (∑ i ∈ insert a s, ((j i).choose (k+1) : F) * v i) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          exact fun i _ => pivot (j i) k (j a : F) (v i)
        _ = 0 := by rw [h k hk',h (k+1) hh,mul_zero,mul_zero,zero_add]
    have lost := ih w hw
    have rest : ∀ i ∈ s, v i = 0 := by
      intro i hi
      have hn : (j i : F) ≠ (j a : F) := by
        intro hia
        exact ha ((hj hia) ▸ hi)
      exact (mul_eq_zero.mp (lost i hi)).resolve_left (sub_ne_zero.mpr hn)
    have hs : (∑ i ∈ s, ((j i).choose 0 : F) * v i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      rw [rest i hi,mul_zero]
    have ha0 := h 0 (by rw [Finset.card_insert_of_notMem ha]; exact Nat.succ_pos _)
    rw [Finset.sum_insert ha, hs] at ha0
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | ht
    · simpa only [Nat.choose_zero_right,Nat.cast_one,one_mul,add_zero] using ha0
    · exact rest i ht

end Cyc22.Prime11
end
