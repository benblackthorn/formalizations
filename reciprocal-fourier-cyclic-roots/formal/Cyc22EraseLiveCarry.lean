module

public import Cyc22EraseLiveSlope
public import Mathlib.Data.Finset.Card

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

/-- Vanishing of the function outside a prescribed set. -/
@[expose] def Carried (S : Finset Key) (u : Key → Key) : Prop :=
  ∀ x, x ∉ S → u x = 0

/-- Product of a function with the linear factor vanishing at a. -/
@[expose] def cut (a : Key) (u : Key → Key) (x : Key) := (x-a)*u x

theorem mu_cut (a : Key) (u : Key → Key) (j : ℕ) :
    mu (cut a u) j = mu u (j+1) - a * mu u j := by
  unfold mu cut
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [pow_succ]
  ring

theorem Carried.drop {S : Finset Key} {u : Key → Key} (h : Carried S u)
    (a : Key) : Carried (S.erase a) (cut a u) := by
  intro x off
  by_cases e : x = a
  · rw [cut,e,sub_self,zero_mul]
  have miss : x ∉ S := fun hx => off (Finset.mem_erase.mpr ⟨e,hx⟩)
  rw [cut,h x miss,mul_zero]

theorem zero_moments (m : ℕ) (S : Finset Key) (u : Key → Key)
    (size : S.card = m) (supp : Carried S u)
    (dead : ∀ j, j < m → mu u j = 0) : ∀ x, u x = 0 := by
  induction m generalizing S u with
  | zero =>
    intro x
    exact supp x (by rw [Finset.card_eq_zero.mp size]; simp)
  | succ m ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by rw [size]; exact Nat.zero_lt_succ _)
    have all : ∀ x, cut a u x = 0 := by
      apply ih (S.erase a) (cut a u) (Nat.succ.inj ((Finset.card_erase_add_one ha).trans size))
        (supp.drop a)
      intro j lt
      rw [mu_cut,dead (j+1) (Nat.succ_lt_succ lt),dead j (Nat.lt_succ_of_lt lt),mul_zero,sub_zero]
    have other (x : Key) (ne : x ≠ a) : u x = 0 :=
      cancel (x-a) _ (sub_ne_zero.mpr ne) (all x)
    have e := dead 0 (Nat.zero_lt_succ m)
    rw [mu, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
        (fun x _ ne => by rw [other x ne,zero_mul]),pow_zero,mul_one] at e
    intro x
    by_cases h : x = a
    · rw [h,e]
    exact other x h

/-- First power sum of the selected keys. -/
@[expose] def keySum (S : Finset Key) := ∑ x ∈ S, x
/-- Second power sum of the selected keys. -/
@[expose] def squares (S : Finset Key) := ∑ x ∈ S, x^2

theorem quadratic (n : ℕ) (S : Finset Key) (u : Key → Key)
    (size : S.card = n+2) (supp : Carried S u)
    (dead : ∀ j, j < n → mu u j = 0) :
    2 * mu u (n+2) =
      2 * keySum S * mu u (n+1) + (squares S - keySum S ^ 2) * mu u n := by
  induction n generalizing S u with
  | zero =>
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp size
    have kill (x : Key) : cut a (cut b u) x = 0 := by
      by_cases e : x = a
      · simp [cut,e]
      by_cases d : x = b
      · simp [cut,d]
      have miss := supp x (by simp [e,d])
      simp only [cut,miss,mul_zero]
    have eqn : mu (cut a (cut b u)) 0 = 0 := by simp [mu,kill]
    rw [mu_cut,mu_cut,mu_cut] at eqn
    change mu u 2 - b*mu u 1 - a*(mu u 1 - b*mu u 0) = 0 at eqn
    have s1 : keySum {a,b} = a+b := by simp [keySum,ne]
    have s2 : squares {a,b} = a^2+b^2 := by simp [squares,ne]
    rw [s1,s2]
    calc
      _ = 2 * (mu u 2 - b*mu u 1 - a*(mu u 1 - b*mu u 0)) +
          (2*(a+b)*mu u 1 + (a^2 + b^2 - (a+b)^2)*mu u 0) := by ring
      _ = _ := by rw [eqn,mul_zero,zero_add]
  | succ n ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by rw [size]; exact Nat.zero_lt_succ _)
    have eqn := ih (S.erase a) (cut a u) (Nat.succ.inj ((Finset.card_erase_add_one ha).trans size))
      (supp.drop a) (by
        intro j lt
        rw [mu_cut,dead (j+1) (Nat.succ_lt_succ lt),
          dead j (Nat.lt_succ_of_lt lt),mul_zero,sub_zero])
    rw [mu_cut,mu_cut,mu_cut,dead n (Nat.lt_succ_self n),mul_zero,sub_zero] at eqn
    have s1 : keySum S = a + keySum (S.erase a) :=
      (Finset.add_sum_erase S (fun x => x) ha).symm
    have s2 : squares S = a^2 + squares (S.erase a) :=
      (Finset.add_sum_erase S (fun x => x^2) ha).symm
    rw [s1,s2]
    calc
      _ = 2 * (mu u (n+2+1) - a*mu u (n+2)) + 2*a*mu u (n+2) := by ring
      _ = _ := by rw [eqn]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
