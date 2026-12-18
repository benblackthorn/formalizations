module

public import ConductorDescent.Further.AtFortyFour.Higher
public import ConductorDescent.Further.AtFortyFour.Time
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Star.BigOperators

/-!
# Binomial coefficients of one row at each lag

Removing the constant term from each letter polynomial subtracts two
row moments. Both vanish in degrees from one to 2p − 1 because the
completed row and its conjugate sum to zero.
-/

public section

namespace ConductorDescent.FortyFour

open Finset Polynomial

variable {p n q : ℕ} {G : Type*} [Fintype G] [CommGroup G]

/-- The degree-`i` coefficient of `(1 + X)^e - 1` modulo `p`. -/
@[expose]
def coeffAt (p i e : ℕ) : ZMod p :=
  if i = 0 then 0 else e.choose i

private theorem read_coeff (x k : ℕ) :
    (((X + 1) ^ x - 1 : (ZMod p)[X]).coeff k) = coeffAt p k x := by
  rw [coeff_sub, coeff_X_add_one_pow, coeff_one]
  by_cases h : k = 0 <;> simp [h, coeffAt]

private theorem product_coeff (x y k : ℕ) (hk : 0 < k) :
    ∑ ij ∈ antidiagonal k, coeffAt p ij.1 x * coeffAt p ij.2 y =
      (((x+y).choose k : ℕ) : ZMod p) - x.choose k - y.choose k := by
  let u := (X + 1 : (ZMod p)[X])
  have h : (u^x-1)*(u^y-1) = u^(x+y)-u^x-u^y+1 := by
    rw [pow_add, sub_mul, mul_sub, mul_one, one_mul, sub_sub_eq_add_sub, add_sub_right_comm]
  have hc := congrArg (fun P => P.coeff k) h
  simp only [coeff_mul, u, read_coeff] at hc
  simpa only [coeff_add, coeff_sub, coeff_X_add_one_pow,
    coeff_one, ite_eq_right hk.ne', add_zero] using hc

/-- Collect the degree-`k` products of the two letter polynomials with constant terms removed,
indexed by right lag. -/
@[expose]
noncomputable def lagMoment (p : ℕ) (v : G → Fin q) (k : ℕ) :=
  ∑ ij ∈ antidiagonal k,
    back (fun x => coeffAt p ij.1 (v x).val) *
    direct (fun x => coeffAt p ij.2 (q - (v x).val))

theorem read_lagMoment (hp : p.Prime) (lo : 3 ≤ p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (v : G → Fin (p ^ (n + 2))) (hs : rowSum (powerRow ζ v) = -1)
    (t : G) {k : ℕ} (pos : 0 < k) (hk : k < 2 * p) :
    (lagMoment p v k).coeff t =
      ∑ x, (((v x).val + p ^ (n+2) - (v (x*t)).val).choose k : ZMod p) := by
  let q := p ^ (n+2)
  have h1 : ∑ x, ((v x).val.choose k : ZMod p) = 0 := by
    have row := transfer_row hs (fun x => (v x).val) (ζ := ζ) (fun _ => rfl)
      (fun a => (a.choose k : ZMod p)) (zero_moments hp lo hζ hk)
    simpa only [Nat.choose_eq_zero_of_lt pos, Nat.cast_zero, zero_add] using row
  have hh : rowSum (fun x => star (powerRow ζ v x)) = -1 := by
    rw [rowSum, ← star_sum]
    exact (congrArg star hs).trans (by simp)
  have inv (x) : star (powerRow ζ v x) = ζ ^ (q - (v x).val) := by
    have h := power_difference hζ ⟨0, pow_pos hp.pos _⟩ (v x)
    simpa [powerRow, q] using h.symm
  have h2 : ∑ x, ((q - (v (x*t)).val).choose k : ZMod p) = 0 := by
    have row := transfer_row hh (fun x => q - (v x).val) inv
      (fun a => (a.choose k : ZMod p)) (zero_moments hp lo hζ hk)
    rw [← Equiv.sum_comp (Equiv.mulRight t)] at row
    simpa only [Nat.choose_eq_zero_of_lt pos, Nat.cast_zero, zero_add, Equiv.coe_mulRight] using row
  rw [lagMoment, MonoidAlgebra.coeff_sum, sum_apply]
  simp_rw [read_product]
  rw [Finset.sum_comm]
  simp_rw [product_coeff _ _ k pos, Finset.sum_sub_distrib]
  rw [h1, h2, sub_zero, sub_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_assoc (v (x*t)).isLt.le]

end ConductorDescent.FortyFour
