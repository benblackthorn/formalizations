module

public import Cyc22DigitsLabelCentralMoment
import Mathlib.LinearAlgebra.Lagrange

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {Q : Polynomial F}

theorem has_value (hn : Q ≠ 0) (hq : Q.degree < ((3 : ℕ) : WithBot ℕ)) :
    ∃ x, Q.eval x ≠ 0 := by
  by_contra h
  apply hn
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (Finset.univ : Keys)
  · rw [Finset.card_univ,ZMod.card]
    exact hq.trans_le (WithBot.coe_le_coe.mpr (by decide))
  · rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · intro x _
    rw [Polynomial.eval_zero]
    exact not_ne_iff.mp fun he => h ⟨x,he⟩

theorem eliminate_two (p : Pencil C D 9 2)
    (he : D.card = 4 ∨ D.card = 5) (hf : C ∪ D = Finset.univ) : False := by
  obtain ⟨P,Q,hp,hq,ha,hb,hn,hk⟩ := p 1
  have eq (x : F) : Q.eval x = Q.coeff 0 := by
    rw [eval_range hq (by decide)]
    simp [Finset.sum_range_succ,hk]
  obtain ⟨x,hx⟩ := has_value hn (hq.trans_le (WithBot.coe_le_coe.mpr (by decide)))
  have hs := restrict_sum ha hb (fun t => t^0)
    (fun t h => False.elim (h (hf.symm ▸ Finset.mem_univ t)))
    (field_zero hp (by decide) 0 (by decide)) (field_zero hq (by decide) 0 (by decide))
  simp only [eq,pow_zero,mul_one,Finset.sum_const,nsmul_eq_mul] at hs
  have hne : (D.card : F) ≠ 0 := by rcases he with h|h <;> rw [h] <;> decide
  exact hx ((eq x).trans ((mul_eq_zero.mp hs).resolve_left hne))

theorem two_terms (hq : Q.degree < ((3 : ℕ) : WithBot ℕ))
    {d : ℕ} (hd : d = 1 ∨ d = 2) (hk : Q.coeff (3-d) = 0) (x : F) :
    Q.eval x = Q.coeff 0 + Q.coeff d * x^d := by
  rw [eval_range hq (by decide)]
  rcases hd with rfl|rfl
  · change Q.coeff 2 = 0 at hk
    simp [Finset.sum_range_succ,hk]
  · change Q.coeff 1 = 0 at hk
    simp [Finset.sum_range_succ,hk]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
