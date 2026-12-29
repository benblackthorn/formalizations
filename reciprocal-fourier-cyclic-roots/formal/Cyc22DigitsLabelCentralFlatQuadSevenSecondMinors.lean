module

public import Cyc22DigitsLabelCentralFlatQuadSevenEntries

import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- Bilinear coefficient difference for a principal two-by-two minor. -/
abbrev term (A B : Triple) (i j : Fin 4) (k l : ℕ) :=
  entry A B i i k * entry A B j j l - entry A B j i k * entry A B i j l

/-- Convolution for one degree of a principal two-by-two minor. -/
abbrev sumTerms (A B : Triple) (i j : Fin 4) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), term A B i j k (n-k)

theorem two_terms (A B : Triple) (i j : Fin 4) {n : ℕ} (hn : n ≤ 6) :
    (two (surplus A B) i j).coeff n = sumTerms A B i j n := by
  rw [two,mul_comm (surplus A B i j) (surplus A B j i),Polynomial.coeff_sub,
    Polynomial.coeff_mul,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he := Finset.mem_range.mp hk
  simp only [term,surplus_get A B _ _ (by omega : k ≤ 6),
    surplus_get A B _ _ (by omega : n-k ≤ 6)]

/-- Four diagonal coefficients and the five principal pairs of
columns which can reach relative degree at most six. -/
abbrev small (A B : Triple) (n : ℕ) :=
  (if n = 0 then (1:F) else 0) +
  (entry A B 0 0 n + entry A B 1 1 n + entry A B 2 2 n + entry A B 3 3 n) +
  (sumTerms A B 0 2 n + sumTerms A B 0 3 n + sumTerms A B 1 2 n +
    sumTerms A B 1 3 n + sumTerms A B 2 3 n)

theorem small_get (A B : Triple) {n : ℕ} (hn : n ≤ 6) :
    (reducedGrid A B).det.coeff n = small A B n := by
  rw [small_determinant A B hn]
  simp only [singles,pairs,Polynomial.coeff_add,Polynomial.coeff_one,
    surplus_get A B _ _ hn,two_terms A B _ _ hn,small]

/-- j!/(j+n)! in F₁₁, with the least absolute integer representative. -/
abbrev ratios (j : Fin 4) (n : Fin 7) : F :=
  ![![1,1,-5,2,-5,-1,-2],
    ![1,-5,2,-5,-1,-2,-5],
    ![1,4,1,-2,-4,1,-4],
    ![1,3,5,-1,3,-1,-5]] j n

theorem ratios_read (j : Fin 4) (n : Fin 7) :
    (j.val.factorial : F) / ((j.val+n.val).factorial : F) = ratios j n := by
  fin_cases j <;> fin_cases n <;> decide +kernel

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
