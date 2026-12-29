module

public import Cyc22EraseLiveSix
public import Cyc22EraseLiveTiltModes

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

/-- Correction subtracting a scalar multiple of the coordinate times a second function. -/
@[expose] def correct (s u : Key → Key) (c x : Key) := u x - c*x*s x

theorem mu_correct (s u : Key → Key) (c : Key) (j : ℕ) :
    mu (correct s u c) j = mu u j - c * mu s (j+1) := by
  unfold mu correct
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [pow_succ]
  ring

theorem shift_low {s u : Key → Key} {n : ℕ} {σ : Key}
    (low : Low n s) (tilt : Tilt n σ s u) (c : Key) :
    Low (n+1) (correct s u c) := by
  intro j bound
  rw [mu_correct,low (j+1) (by rwa [Nat.add_right_comm, Nat.add_assoc]),
    tilt.low j bound,mul_zero,sub_zero]

theorem means {Q R : Finset Key} {s t u v : Key → Key} {σ τ : Key}
    (cq : Q.card = 5) (cr : R.card = 6)
    (h : Contact Q R (fun x => s x+t x) (fun x => s x-t x))
    (p : Carried Q (fun x => u x+v x)) (m : Carried R (fun x => u x-v x))
    (ls : Low 7 s) (lt : Low 4 t) (as' : Tilt 7 σ s u) (at' : Tilt 4 τ t v)
    (proper : mu t 7 ≠ 0) : σ + τ = 0 := by
  obtain ⟨c,e,front⟩ := as'.edge 3 (by decide)
  obtain ⟨d,f,back⟩ := at'.edge 6 (by decide)
  have west : Low 7 (correct s u c) := by
    intro j bound
    by_cases h3 : j = 3
    · subst j
      rw [mu_correct,front,sub_self]
    have small : j < 4 := by
      apply Nat.lt_of_not_ge
      intro h
      have bad : 11 ≤ j + 7 := Nat.add_le_add_right h 7
      exact (Nat.not_lt_of_ge bad) bound
    exact shift_low ls as' c j
      (Nat.add_lt_add_right (lt_of_le_of_ne (Nat.le_of_lt_succ small) h3) 8)
  have plus : Carried Q (fun x => correct s u c x + correct t v c x) := by
    intro x off
    calc
      _ = (u x+v x)-c*x*(s x+t x) := by unfold correct; ring
      _ = 0 := by
        have a : u x+v x = 0 := p x off
        have b : s x+t x = 0 := h.plus x off
        rw [a,b,mul_zero,sub_zero]
  have minus : Carried R (fun x => correct s u c x - correct t v c x) := by
    intro x off
    calc
      _ = (u x-v x)-c*x*(s x-t x) := by unfold correct; ring
      _ = 0 := by
        have a : u x-v x = 0 := m x off
        have b : s x-t x = 0 := h.minus x off
        rw [a,b,mul_zero,sub_zero]
  have last := matching cq cr (h.condition cq cr) plus minus west (shift_low lt at' c)
  change mu (correct t v c) 6 = 0 at last
  rw [mu_correct,back,← sub_mul,mul_comm] at last
  have agree := sub_eq_zero.mp (cancel _ _ proper last)
  rw [← e,← f,agree,← mul_add, show ((7 : ℕ) : Key) + ((4 : ℕ) : Key) = 0 by decide,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
