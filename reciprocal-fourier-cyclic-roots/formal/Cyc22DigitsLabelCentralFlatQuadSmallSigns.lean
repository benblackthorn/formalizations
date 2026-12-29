module

public import Cyc22DigitsLabelCentralFlatQuadGateJets
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

/-- Multiply by i copies of x−1 and j copies of x+1.
The sign flip on the first i copies is restored separately. -/
theorem balance_pair (N : Keys) (i j d : ℕ) (hs : d+i+j = 9) :
    InkBalance N d (fun x => (x-1)^i * (x+1)^j) := by
  induction j generalizing d with
  | zero =>
    induction i generalizing d with
    | zero =>
      have he : d = 9 := by omega
      subst d
      simpa only [pow_zero,one_mul] using ink_one N
    | succ i ih =>
      simpa only [pow_zero,mul_one,pow_succ] using ink_step (ih (d+1) (by omega)) 1
  | succ j ih =>
    simpa only [sub_neg_eq_add,pow_succ,mul_assoc] using ink_step (ih (d+1) (by omega)) (-1)

/-- Negative twice the sum of mixed powers over the selected keys. -/
abbrev tight (N : Keys) (i j : ℕ) := -2 * (∑ s ∈ N, (1-s)^i * (s+1)^j)

theorem wedge_tight (N : Keys) {i j : ℕ} (hs : i+j ≤ 9) :
    wedge N i j = tight N i j := by
  have he := balance_pair N i j (9-(i+j)) (by omega) 0 (Nat.zero_le _)
  simp only [pow_zero,mul_one] at he
  have hv (x : F) : (1-x)^i = (-1)^i * (x-1)^i := by
    rw [← mul_pow,neg_one_mul,neg_sub]
  simp only [wedge,tight,hv]
  calc
    _ = (-1)^i * (∑ x : F, fieldInk N x * ((x-1)^i*(x+1)^j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by
      rw [he]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

/-- Matrix of restricted mixed power sums at positive exponents. -/
abbrev basis (N : Keys) : Grid3 F := fun i j => tight N (col i) (col j)

theorem basis_eq (N : Keys) : initial N = basis N := by
  funext i j
  have ha := col_limit i
  have hb := col_limit j
  exact wedge_tight N (i := col i) (j := col j) (by omega)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
