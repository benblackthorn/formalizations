module

public import Cyc22EraseLiveCarry

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {Q R : Finset Key} {W D : Key → Key}

/-- Two supported functions agreeing through moment six with a nonzero value. -/
structure Contact (Q R : Finset Key) (W D : Key → Key) : Prop where
  plus : Carried Q W
  minus : Carried R D
  base : ∀ j, j < 4 → mu W j = 0
  agree : ∀ j, j < 7 → mu D j = mu W j
  some : ∃ x, W x ≠ 0 ∨ D x ≠ 0

theorem Contact.fifth (h : Contact Q R W D) (cq : Q.card = 5) :
    mu W 5 = keySum Q * mu W 4 := by
  have eqn := quadratic 3 Q W cq h.plus (fun j hj => h.base j (Nat.lt_succ_of_lt hj))
  change 2 * mu W 5 = 2 * keySum Q * mu W 4 + (squares Q - keySum Q^2)*mu W 3 at eqn
  rw [h.base 3 (by decide),mul_zero,add_zero] at eqn
  apply sub_eq_zero.mp
  apply cancel 2 _ (by decide)
  rw [mul_sub,eqn,mul_assoc,sub_self]

theorem Contact.fourth_ne (h : Contact Q R W D) (cq : Q.card = 5) (cr : R.card = 6) :
    mu W 4 ≠ 0 := by
  intro killed
  have vanish : ∀ j, j < 5 → mu W j = 0 := by
    intro j hj
    by_cases e : j = 4
    · rw [e,killed]
    exact h.base j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) e)
  have plus := zero_moments 5 Q W cq h.plus vanish
  have minus : ∀ x, D x = 0 := by
    apply zero_moments 6 R D cr h.minus
    intro j hj
    rw [h.agree j (Nat.lt_succ_of_lt hj)]
    by_cases e : j = 5
    · rw [e,h.fifth cq,killed,mul_zero]
    exact vanish j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) e)
  obtain ⟨x,hx⟩ := h.some
  exact hx.elim (fun ne => ne (plus x)) (fun ne => ne (minus x))

theorem Contact.sixth (h : Contact Q R W D) (cq : Q.card = 5) :
    2*mu W 6 = 2*keySum Q*mu W 5 + (squares Q - keySum Q^2)*mu W 4 := by
  let U := cut 0 W
  have shift (j : ℕ) : mu U j = mu W (j+1) := by
    dsimp only [U]
    rw [mu_cut,zero_mul,sub_zero]
  have carrier : Carried Q U := by
    intro x off
    simp only [U,cut,h.plus x off,mul_zero]
  have eqn := quadratic 3 Q U cq carrier (by
    intro j hj
    rw [shift,h.base (j+1) (Nat.succ_lt_succ hj)])
  rw [shift,shift,shift] at eqn
  exact eqn

theorem Contact.condition (h : Contact Q R W D) (cq : Q.card = 5) (cr : R.card = 6) :
    squares Q - squares R + (keySum Q - keySum R)^2 = 0 := by
  have second := quadratic 4 R D cr h.minus (by
    intro j hj
    rw [h.agree j (hj.trans (by decide : (4:ℕ) < 7)),h.base j hj])
  change 2*mu D 6 = 2*keySum R*mu D 5 + (squares R - keySum R^2)*mu D 4 at second
  rw [h.agree 6 (by decide),h.agree 5 (by decide),h.agree 4 (by decide)] at second
  have eqn := (h.sixth cq).symm.trans second
  rw [h.fifth cq] at eqn
  apply cancel (mu W 4) _ (h.fourth_ne cq cr)
  calc
    _ = (2*keySum Q*(keySum Q*mu W 4) + (squares Q - keySum Q^2)*mu W 4) -
      (2*keySum R*(keySum Q*mu W 4) + (squares R - keySum R^2)*mu W 4) := by ring
    _ = 0 := sub_eq_zero.mpr eqn

theorem contact_of_modes {s t : Key → Key} (long : Low 7 s) (short : Low 4 t)
    (plus : Carried Q (fun x => s x + t x)) (minus : Carried R (fun x => s x - t x))
    (nz : ∃ x, s x ≠ 0 ∨ t x ≠ 0) :
    Contact Q R (fun x => s x + t x) (fun x => s x - t x) := by
  have sum (j : ℕ) : mu (fun x => s x + t x) j = mu s j + mu t j := by
    simp only [mu,add_mul,Finset.sum_add_distrib]
  have sub (j : ℕ) : mu (fun x => s x - t x) j = mu s j - mu t j := by
    simp only [mu,sub_mul,Finset.sum_sub_distrib]
  refine ⟨plus,minus,?_,?_,?_⟩
  · intro j hj
    rw [sum,long j (Nat.add_lt_add_right hj 7),
      short j (Nat.add_lt_add_right (hj.trans (by decide : (4:ℕ) < 7)) 4),add_zero]
  · intro j hj
    rw [sub,sum,short j (Nat.add_lt_add_right hj 4),sub_zero,add_zero]
  · obtain ⟨x,hx⟩ := nz
    refine ⟨x,?_⟩
    by_cases e : s x + t x = 0
    · right
      intro bad
      have same : s x = t x := sub_eq_zero.mp bad
      rw [same,← two_mul] at e
      have tz := cancel 2 _ (by decide) e
      exact hx.elim (fun ne => ne (same.trans tz)) (fun ne => ne tz)
    exact Or.inl e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
