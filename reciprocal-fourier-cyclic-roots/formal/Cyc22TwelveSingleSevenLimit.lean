module

public import Cyc22ReversePencils
import Mathlib.Algebra.Polynomial.Roots

/-! A seven-point sign class forces the other sign to kill a nonzero linear polynomial. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact
open Polynomial

variable {M N : Finset K}

theorem reverse_sign (h : Reverse.SignedPencil M N 7 2) : Reverse.SignedPencil N M 7 2 := by
  obtain ⟨A,B,ha,hb,hn,hM,hN⟩ := h
  refine ⟨A, -B, ha, by rwa [natDegree_neg], neg_ne_zero.mpr hn, ?_, ?_⟩
  · intro x hx
    rw [eval_neg, ← sub_eq_add_neg]
    exact hN x hx
  · intro x hx
    rw [eval_neg, sub_neg_eq_add]
    exact hM x hx

theorem bounded_sign (h : Reverse.SignedPencil M N 7 2) (hN : 2 ≤ N.card) :
    M.card ≤ 6 := by
  by_contra hbig
  obtain ⟨A,B,ha,hb,hn,h₀,h₁⟩ := h
  have he : A+B = 0 := by
    refine (A+B).eq_zero_of_natDegree_lt_card_of_eval_eq_zero' M ?_ ?_
    · intro x hx
      rw [eval_add]
      exact h₀ x hx
    · exact (natDegree_add_le _ _).trans_lt (by omega)
  apply hn
  refine B.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' N ?_ (by omega)
  intro x hx
  have hp := congrArg (fun P : Polynomial K => P.eval x) he
  change (A+B).eval x = (0 : Polynomial K).eval x at hp
  rw [eval_add, eval_zero] at hp
  have hs : A.eval x = B.eval x := sub_eq_zero.mp (h₁ x hx)
  rw [hs, ← two_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_left (by decide)

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
