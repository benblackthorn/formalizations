module

public import BHSecantStatement

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange

/-! Interpolate the translated powers at negated permutation values. The coefficient
of degree `h - j` then gives a polynomial of degree at most `h` for the `j`th power
of the permutation. -/

public section

namespace Butson

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

private theorem binomial_unit {h k : ℕ} (hp : h < p) (hk : k ≤ h) :
    (h.choose k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hc : h.choose k ∣ h.factorial :=
    ⟨k.factorial * (h - k).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]⟩
  exact hp.not_ge ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp (hd.trans hc))

private theorem power_representative (π : Equiv.Perm (ZMod p)) {h : ℕ} (hp : h < p)
    (e : ZMod p) (he : ∀ x y, (π x - π y) ^ h = e * (x - y) ^ h)
    (j : ℕ) (hj : j ≤ h) :
    ∃ f : (ZMod p)[X], f.natDegree ≤ h ∧ ∀ x, f.eval x = π x ^ j := by
  have card : h + 1 ≤ (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    exact hp
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq card
  let v : ZMod p → ZMod p := fun y => -π y
  have hv : Function.Injective v := neg_injective.comp π.injective
  have interpolate (x : ZMod p) :
      (X + C (π x)) ^ h = Lagrange.interpolate s v (fun y => e * (x - y) ^ h) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hv.injOn
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
      rw [natDegree_pow, natDegree_X_add_C, mul_one, hs]
      exact Nat.lt_succ_self h
    · intro y _
      rw [eval_pow, eval_add, eval_X, eval_C, show v y = -π y from rfl, add_comm,
        ← sub_eq_add_neg, he]
  have hc := binomial_unit hp (Nat.sub_le h j)
  refine ⟨(∑ y ∈ s, C e * (X - C y) ^ h * C ((Lagrange.basis s v y).coeff (h - j))) *
    C (h.choose (h - j) : ZMod p)⁻¹, ?_, ?_⟩
  · refine (natDegree_mul_C_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
    intro y _
    refine (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  · intro x
    have coeff := congrArg (fun f : (ZMod p)[X] => f.coeff (h - j)) (interpolate x)
    simp only [coeff_X_add_C_pow, Nat.sub_sub_self hj, Lagrange.interpolate_apply,
      finsetSum_coeff, coeff_C_mul] at coeff
    rw [eval_mul, eval_C, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    rw [← coeff, mul_inv_cancel_right₀ hc]

/-- At each step the degree increases by at most `h`, so it stays below the
field size until uniqueness of the representative brings it back down to `h`. -/
private theorem degree_bound (π : Equiv.Perm (ZMod p)) {h : ℕ} (hh : 0 < h)
    (hp : 2 * h < p) (powers : ∀ j : ℕ, j ≤ h →
      ∃ g : (ZMod p)[X], g.natDegree ≤ h ∧ ∀ x, g.eval x = π x ^ j) :
    ∃ f : (ZMod p)[X], f.natDegree ≤ 1 ∧ ∀ x, f.eval x = π x := by
  obtain ⟨f, hf, eval⟩ := powers 1 hh
  simp only [pow_one] at eval
  have degree (j : ℕ) (hj : j ≤ h) : j * f.natDegree ≤ h := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      obtain ⟨g, hg, heval⟩ := powers (j + 1) hj
      have eq : f ^ (j + 1) = g := by
        apply eq_of_degrees_lt_of_eval_finset_eq univ
        · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
          rw [card_univ, ZMod.card, natDegree_pow, Nat.succ_mul]
          exact (Nat.add_le_add prev hf).trans_lt (by rwa [← two_mul])
        · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
          rw [card_univ, ZMod.card]
          exact hg.trans_lt (show h < p by omega)
        · intro x _
          rw [eval_pow, eval, heval]
      rw [← natDegree_pow, eq]
      exact hg
  refine ⟨f, Nat.le_of_mul_le_mul_left (c := h) ?_ hh, eval⟩
  rw [mul_one]
  exact degree h le_rfl

/-- The constant secant character criterion at every odd prime. -/
theorem secant_rigidity : SecantRigidity := by
  intro p inst hodd π h
  obtain ⟨ε, hε⟩ := h
  have hp := (Fact.out : p.Prime).two_le
  have odd := Nat.odd_iff.mp hodd
  have char : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have identity (x y : ZMod p) : (π x - π y) ^ (p / 2) = (ε : ZMod p) * (x - y) ^ (p / 2) := by
    by_cases hxy : x = y
    · subst y
      simp [zero_pow (show p / 2 ≠ 0 by omega)]
    have e := quadraticChar_eq_pow_of_char_ne_two' char ((π x - π y) / (x - y))
    rw [hε x y hxy, ZMod.card, div_pow] at e
    exact (div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hxy))).mp e.symm
  obtain ⟨f, hf, eval⟩ := degree_bound π (h := p / 2) (by omega) (by omega)
    (power_representative π (by omega) ε identity)
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf
  simp only [eval_add, eval_mul, eval_C, eval_X] at eval
  refine ⟨a, b, ?_, fun x => (eval x).symm⟩
  intro ha
  have eq : π 0 = π 1 := by rw [← eval, ← eval, ha, zero_mul, zero_mul]
  exact zero_ne_one (π.injective eq)

end Butson
