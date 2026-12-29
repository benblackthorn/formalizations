module

public import Cyc22IntegralRecord

/-! Coefficient testing at distinct field points by the original bounded-roots supplier. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BelowDegree bounded_roots)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Polynomial constructed from the first n field coefficients. -/
@[expose] noncomputable def paint (c : ℕ → F) (n : ℕ) : F[X] :=
  ∑ i ∈ Finset.range n, C (c i) * X ^ i

theorem paint_eval (c : ℕ → F) (n : ℕ) (z : F) :
    (paint c n).eval z = view c n z := by
  change (evalRingHom z) (paint c n) = _
  rw [paint, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, map_pow]
  change eval z (C _) * eval z X ^ k = _
  rw [eval_C, eval_X]

theorem paint_coeff (c : ℕ → F) (n k : ℕ) :
    (paint c n).coeff k = if k < n then c k else 0 := by
  rw [paint, sum_coeff]
  by_cases h : k < n
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hi
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hi]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have he : i ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_of_not_gt h))
    simp [coeff_C_mul, coeff_X_pow, Ne.symm he]

theorem paint_bound (c : ℕ → F) (n : ℕ) : BelowDegree (paint c n) n := by
  by_cases he : paint c n = 0
  · exact Or.inl he
  right
  by_contra h
  apply leadingCoeff_ne_zero.mpr he
  change (paint c n).coeff (paint c n).natDegree = 0
  rw [paint_coeff, ite_eq_right h]

theorem test (c : ℕ → F) {R : Keys} {n : ℕ} (hn : n ≤ R.card)
    (h : ∀ z ∈ R, view c n z = 0) (i : ℕ) (hi : i < n) : c i = 0 := by
  have he : paint c n = 0 := bounded_roots (paint_bound c n) hn (fun z hz => by
    rw [paint_eval, h z hz])
  have e := paint_coeff c n i
  rw [ite_eq_left hi, he, coeff_zero] at e
  exact e.symm

theorem recover (c : ℕ → F) {R : Keys} {n : ℕ} (hn : R.card = n)
    (hc : c n ≠ 0) (h : ∀ z ∈ R, view c (n + 1) z = 0) (z : F)
    (hz : view c (n + 1) z = 0) : z ∈ R := by
  by_contra hh
  have he : n + 1 ≤ (insert z R).card := by rw [Finset.card_insert_of_notMem hh, hn]
  refine hc (test c he ?_ n (Nat.lt_succ_self n))
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hz
  · exact h w hw

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
