module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Entrywise positive Fourier orthogonality at a primitive 22nd root. No matrix imports. -/

public section

open scoped BigOperators ComplexConjugate

namespace Legendre.Kary.Signed.Cyclic22Shore

/-- Positive physical Fourier entry, with ordinary natural exponents. -/
@[expose] noncomputable def positiveFourier22 (q : ℂ) (x y : Fin 22) : ℂ :=
  q ^ (x.val * y.val)

private theorem conj_primitive22_eq_inv {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    conj q = q⁻¹ := by
  have hp : (Complex.normSq q) ^ (22 : ℕ) = 1 := by
    rw [← map_pow, hq.pow_eq_one, Complex.normSq_one]
  have hn : Complex.normSq q = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg q) (by decide : (22 : ℕ) ≠ 0)).mp hp
  rw [Complex.inv_def, hn, inv_one, Complex.ofReal_one, mul_one]

private theorem root_power22 {q : ℂ} (hq : IsPrimitiveRoot q 22) (a : ℕ) :
    (q ^ a) ^ (22 : ℕ) = 1 := by
  rw [← pow_mul, Nat.mul_comm a 22, pow_mul, hq.pow_eq_one, one_pow]

private theorem sum_fin22_pow_zero (r : ℂ) (h1 : r ≠ 1) (h22 : r ^ (22 : ℕ) = 1) :
    (∑ y : Fin 22, r ^ y.val) = 0 := by
  rw [(Finset.sum_range (n := 22) (fun k : ℕ => r ^ k)).symm,
    geom_sum_eq h1 22, h22, sub_self, zero_div]

/-- The entrywise identity F times its entrywise conjugate equals 22 I;
the sum is over the common, literal row/column labels. -/
theorem positive_fourier22_mul_conj {q : ℂ} (hq : IsPrimitiveRoot q 22) (x j : Fin 22) :
    (∑ y : Fin 22, positiveFourier22 q x y * conj (positiveFourier22 q y j)) =
      if x = j then 22 else 0 := by
  let r : ℂ := q ^ x.val / q ^ j.val
  have hq0 : q ≠ 0 := hq.ne_zero (by decide)
  have hc := conj_primitive22_eq_inv hq
  have hsum :
      (∑ y : Fin 22, positiveFourier22 q x y * conj (positiveFourier22 q y j)) =
        ∑ y : Fin 22, r ^ y.val := by
    apply Finset.sum_congr rfl
    intro y _
    change q ^ (x.val * y.val) * conj (q ^ (y.val * j.val)) =
      (q ^ x.val / q ^ j.val) ^ y.val
    rw [div_pow]
    simp only [map_pow, hc, inv_pow, ← pow_mul, div_eq_mul_inv, Nat.mul_comm y.val j.val]
  rw [hsum]
  by_cases hx : x = j
  · have hr : r = 1 := by
      simp only [r, hx, div_self (pow_ne_zero j.val hq0)]
    simp [hr, hx]
  · have hr : r ≠ 1 := by
      intro he
      have heq : q ^ j.val = q ^ x.val := by
        simpa only [one_mul] using (div_eq_iff_mul_eq (pow_ne_zero j.val hq0)).mp he
      exact hx (Fin.ext (hq.pow_inj x.isLt j.isLt heq.symm))
    have hr22 : r ^ (22 : ℕ) = 1 := by
      simp only [r, div_pow, root_power22 hq, div_one]
    simpa only [ite_eq_right hx] using sum_fin22_pow_zero r hr hr22

end Legendre.Kary.Signed.Cyclic22Shore
