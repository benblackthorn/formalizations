module

public import Cyc22EraseLiveCentre
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

/-- Power moment of a function on the eleven-element field. -/
@[expose] def mu (u : Key → Key) (j : ℕ) : Key := ∑ x, u x * x^j
/-- Forward difference under translation by one. -/
@[expose] def diff (u : Key → Key) (x : Key) := u (x+1) - u x
/-- Vanishing of the power moments of degree less than eleven minus n. -/
@[expose] def Low (n : ℕ) (u : Key → Key) : Prop := ∀ j, j+n < 11 → mu u j = 0

theorem cancel (d z : Key) (nd : d ≠ 0) (killed : d*z = 0) : z = 0 := by
  have all : ∀ a b : Key, a ≠ 0 → a*b = 0 → b = 0 := by decide
  exact all d z nd killed

theorem shift (u : Key → Key) (k : ℕ) :
    mu (diff u) k = (∑ x, u x * (x-1)^k) - mu u k := by
  simp only [mu, diff, sub_mul, Finset.sum_sub_distrib]
  refine congrArg (· - ∑ x, u x * x^k) ?_
  refine Finset.sum_bij (fun x _ => x+1) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ e => add_right_cancel e) ?_ ?_
  · intro y _
    exact ⟨y-1,Finset.mem_univ _,sub_add_cancel _ _⟩
  · intro x _
    rw [add_sub_cancel_right]

theorem triangle (u : Key → Key) (k : ℕ) :
    (∑ x, u x * (x-1)^k) =
      ∑ i ∈ Finset.range (k+1), mu u i * (-1)^(k-i) * (k.choose i : Key) := by
  simp only [sub_eq_add_neg, add_pow, Finset.mul_sum, mu, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem digit (u : Key → Key) (j : ℕ) :
    mu (diff u) (j+1) =
      (∑ i ∈ Finset.range j, mu u i * (-1)^(j+1-i) * ((j+1).choose i : Key)) -
        (((j+1 : ℕ) : Key)) * mu u j := by
  rw [shift, triangle, Finset.sum_range_succ, Finset.sum_range_succ,
    Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self, pow_zero,
    show j+1-j = 1 from Nat.add_sub_cancel_left _ _, pow_one, Nat.cast_one]
  ring

theorem integrate {u : Key → Key} {n : ℕ} (low : Low n (diff u)) :
    Low (n+1) u := by
  have all : ∀ b j : ℕ, j < b → j+(n+1) < 11 → mu u j = 0 := by
    intro b
    induction b with
    | zero => intro j lt; exact (Nat.not_lt_zero _ lt).elim
    | succ b ih =>
      intro j lt bound
      have ne : ((j+1 : ℕ) : Key) ≠ 0 := by
        intro zero
        have z := congrArg (fun t : ZMod 11 => t.val) zero
        change (((j+1 : ℕ) : ZMod 11).val) = (0 : ZMod 11).val at z
        have step : j+1+n < 11 := by
          rwa [Nat.add_right_comm, Nat.add_assoc]
        have sm : j+1 < 11 := lt_of_le_of_lt (Nat.le_add_right _ _) step
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt sm, ZMod.val_zero] at z
        exact Nat.succ_ne_zero j z
      have e := low (j+1) (by rwa [Nat.add_right_comm, Nat.add_assoc])
      have drop : (∑ i ∈ Finset.range j, mu u i * (-1)^(j+1-i) *
          ((j+1).choose i : Key)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have sm := Finset.mem_range.mp hi
        rw [ih i (sm.trans_le (Nat.le_of_lt_succ lt))
          ((Nat.add_lt_add_right sm (n+1)).trans bound), zero_mul, zero_mul]
      rw [digit, drop, zero_sub, neg_eq_zero] at e
      exact cancel _ _ ne e
  intro j hj
  exact all (j+1) j (Nat.lt_succ_self j) hj

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
