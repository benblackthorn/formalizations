module

public import Cyc22TwelveSingleSevenPuncture
import Mathlib.Algebra.Polynomial.Roots

/-! The nonzero linear part cannot agree identically with either sign of the long part. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

/-- Two polynomials agreeing up to prescribed signs on a cover of nonzero residues. -/
structure Pencil (M N : Finset K) (A B : Polynomial K) : Prop where
  m : 2 ≤ M.card
  n : 2 ≤ N.card
  cover : M ∪ N = Finset.univ.erase (0 : K)
  long : A.natDegree < 7
  short : B.natDegree < 2
  alive : B ≠ 0
  onM : ∀ x ∈ M, A.eval x + B.eval x = 0
  onN : ∀ x ∈ N, A.eval x - B.eval x = 0

variable {M N : Finset K} {A B : Polynomial K}

theorem distinct_squares (h : Pencil M N A B) : A^2 - B^2 ≠ 0 := by
  intro hz
  have hp : (A-B)*(A+B) = 0 := by
    rw [show (A-B)*(A+B) = A^2 - B^2 by ring, hz]
  apply h.alive
  rcases mul_eq_zero.mp hp with hd|hs
  · refine B.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' M ?_ (h.short.trans_le h.m)
    intro x hx
    have he := h.onM x hx
    rw [sub_eq_zero.mp hd, ← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by decide)
  · refine B.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' N ?_ (h.short.trans_le h.n)
    intro x hx
    have he := congrArg (fun P : Polynomial K => P.eval x) hs
    change (A+B).eval x = (0 : Polynomial K).eval x at he
    rw [eval_add, eval_zero, sub_eq_zero.mp (h.onN x hx), ← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by decide)

theorem shell_dvd (h : Pencil M N A B) : shell ∣ A^2 - B^2 := by
  apply on_puncture
  intro x hx
  have hmem : x ∈ M ∪ N := by
    rw [h.cover]
    exact Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩
  rw [show A^2 - B^2 = (A-B)*(A+B) by ring, eval_mul, eval_sub, eval_add]
  rcases Finset.mem_union.mp hmem with hm|hn
  · rw [h.onM x hm, mul_zero]
  · rw [h.onN x hn, zero_mul]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
