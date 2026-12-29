module

public import Cyc22ElevenResidue
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/- The exact field only.  Neither modular residue field is given
   an embedding from the exact field. -/
namespace Cyc22.Eleven

variable {K : Type} [Field K] [CharZero K] {z q : K}

theorem primitive_data (h : IsPrimitiveRoot z 11) :
    geom z = 0 ∧ Independent z := by
  constructor
  · have hs := h.geom_sum_eq_zero (by decide : 1 < 11)
    change (∑ i ∈ Finset.range (10 + 1), z ^ i) = 0 at hs
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hs
    exact hs
  · have hd : (minpoly ℚ z).natDegree = 10 := by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (by decide),
        Polynomial.natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 11)]
    have hl := linearIndependent_pow (K := ℚ) z
    rw [hd] at hl
    intro v hv i
    have hs : (∑ j : D, (v j : ℚ) • z ^ j.val) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hv
      intro j _
      rw [Algebra.smul_def, map_intCast, mul_comm]
    exact Int.cast_eq_zero.mp
      (Fintype.linearIndependent_iff.mp hl (fun j => (v j : ℚ)) hs i)

omit [CharZero K] in
theorem square11 (h : IsPrimitiveRoot q 22) : IsPrimitiveRoot (q ^ 2) 11 :=
  h.pow_of_dvd (p := 2) (by decide) (by decide)

omit [CharZero K] in
theorem sixth (h : IsPrimitiveRoot q 22) : (q ^ 2) ^ 6 = -q := by
  have ha : IsPrimitiveRoot (q ^ 11) 2 :=
    h.pow_of_dvd (p := 11) (by decide) (by decide)
  rw [← pow_mul]
  change q ^ (11 + 1) = -q
  rw [pow_succ, ha.eq_neg_one_of_two_right, neg_one_mul]

omit [CharZero K] in
theorem negative11 (h : IsPrimitiveRoot q 22) : IsPrimitiveRoot (-q) 11 := by
  rw [← sixth h]
  exact (square11 h).pow_of_coprime 6 (by decide)

omit [CharZero K] in
private theorem shorten (h : IsPrimitiveRoot z 11) (a : ℕ) : z ^ a = z ^ (a % 11) := by
  calc
    _ = z ^ (a % 11 + 11 * (a / 11)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

omit [CharZero K] in
theorem entry_negative (h : IsPrimitiveRoot q 22) (a : ℕ) :
    q ^ a = (-1 : K) ^ a * (-q) ^ (a % 11) := by
  rw [← shorten (negative11 h) a, ← mul_pow, neg_mul_neg, one_mul]

end Cyc22.Eleven
