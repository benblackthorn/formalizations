module

public import Cyc22TwelveSingleSevenFactor
import Mathlib.Algebra.Polynomial.Roots

/-! The signed block is fixed at all nonzero keys except possibly the unique root of the short
  polynomial. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {M N : Finset K} {A B : Polynomial K} {k e x y : K}

theorem short_unique (h : Pencil M N A B) (hx : B.eval x = 0) (hy : B.eval y = 0) :
    x = y := by
  by_contra hxy
  apply h.alive
  refine B.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {x,y} ?_ ?_
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]
      exact hy
  · have h2 : ({x,y} : Finset K).card = 2 := Finset.card_eq_two.mpr ⟨x,y,hxy,rfl⟩
    rw [h2]
    exact h.short

theorem direction (h : Pencil M N A B) (he : e = 1 ∨ e = -1)
    (hf : A = C e * ((X + C k)^5 * B)) (hx : x ≠ 0) (hn : B.eval x ≠ 0) :
    (x ∈ M ∧ (x+k)^5 = -e) ∨ (x ∈ N ∧ (x+k)^5 = e) := by
  have hu : x ∈ M ∪ N := by
    rw [h.cover]
    exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  have hs : e * e = 1 := by rcases he with rfl|rfl <;> simp
  have hv : A.eval x = e * (x+k)^5 * B.eval x := by
    rw [hf, eval_mul, eval_C, eval_mul, eval_pow, eval_add, eval_X, eval_C, mul_assoc]
  have hinv : (x+k)^5 = e * (e * (x+k)^5) := by rw [← mul_assoc, hs, one_mul]
  rcases Finset.mem_union.mp hu with hm|hn'
  · have hm' : e * (x+k)^5 = -1 := by
      apply mul_right_cancel₀ hn
      rw [← hv]
      linear_combination h.onM x hm
    exact Or.inl ⟨hm, hinv.trans (by rw [hm', mul_neg_one])⟩
  · have hp : e * (x+k)^5 = 1 := by
      apply mul_right_cancel₀ hn
      rw [← hv, one_mul]
      exact sub_eq_zero.mp (h.onN x hn')
    exact Or.inr ⟨hn', hinv.trans (by rw [hp, mul_one])⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
