module

public import Cyc22ReverseOverlapInteger
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Reduce modulo the monic eleven-cycle over the integers without reducing the coefficients. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

/-- This is the whole cycle, not its degree-ten cyclotomic factor. -/
@[expose] noncomputable def cycle11 : ℤ[X] := X ^ 11 - 1

theorem cycle_degree : cycle11.natDegree = 11 := by
  simpa only [cycle11, map_one] using (natDegree_X_pow_sub_C (n := 11) (1 : ℤ))

theorem small_remainder (P : ℤ[X]) : (P %ₘ cycle11).natDegree < 11 := by
  have hm : cycle11.Monic := monic_X_pow_sub_one (by decide : 11 ≠ 0)
  have ne : cycle11 ≠ 1 := by
    intro h
    have d := cycle_degree
    rw [h, natDegree_one] at d
    exact (by decide : (0 : ℕ) ≠ 11) d
  have d := natDegree_modByMonic_lt P hm ne
  rwa [cycle_degree] at d

theorem remainder_zero {L : Type} [CommRing L] {r : L} {P : ℤ[X]}
    (e : r ^ 11 = 1) (h : atRoot r P = 0) : atRoot r (P %ₘ cycle11) = 0 := by
  have m : atRoot r cycle11 = 0 := by
    rw [cycle11, map_sub, map_pow, root_X, map_one, e, sub_self]
  have z := congrArg (atRoot r) (modByMonic_add_div P cycle11)
  rw [map_add, map_mul, m, zero_mul, add_zero, h] at z
  exact z

theorem read_small {L : Type} [CommRing L] (r : L) {P : ℤ[X]} (h : P.natDegree < 11) :
    atRoot r P = ∑ i : F, (P.coeff i.val : L) * r ^ i.val := by
  rw [atRoot, IntegralJet.atInt, coe_eval₂RingHom, eval₂_eq_sum_range' _ h]
  symm
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (ZMod.val_lt i)
  · intro i _ j _ e
    exact ZMod.val_injective 11 e
  · intro n hn
    exact ⟨(n : F), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
  · intro i _
    rfl

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
