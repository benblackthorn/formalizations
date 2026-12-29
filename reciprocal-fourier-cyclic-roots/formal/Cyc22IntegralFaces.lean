module

public import Cyc22IntegralConvolution
public import Cyc22IntegralSeries

/-! After cancellation at each nonzero site, two ordinary field polynomials remain per order. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial AdjFold.EvenCenter

variable {U V : Keys}

/-- Ten-term polynomial assembled from successive selected powers. -/
@[expose] noncomputable def face (u : IntegralDual U) (a : Weights)
    (j : ℕ) : F[X] :=
  ∑ k ∈ Finset.range 10, C (pick u a j (k + 1)) * X ^ k

theorem face_coeff (u : IntegralDual U) (a : Weights) (j k : ℕ) :
    (face u a j).coeff k = if k < 10 then pick u a j (k + 1) else 0 := by
  rw [face, sum_coeff]
  by_cases h : k < 10
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hi
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hi]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have he : i ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_of_not_gt h))
    simp [coeff_C_mul, coeff_X_pow, Ne.symm he]

theorem face_far (u : IntegralDual U) (a : Weights) {j k : ℕ}
    (h : U.card + j ≤ k + 1) : (face u a j).coeff k = 0 := by
  rw [face_coeff, pick_far u a h, ite_self]

theorem face_low (u : IntegralDual U) (a : Weights) {j k : ℕ}
    (hj : j < 11) (hk : k + 1 < U.card) :
    (face u a j).coeff k = (a (k + 1)).coeff j := by
  have hu := Finset.card_le_univ U
  rw [ZMod.card] at hu
  rw [face_coeff, ite_eq_left (by omega : k < 10), pick_low u a hj hk]

theorem bundle_read (u : IntegralDual U) (a : Weights) (z : F)
    (hu : 0 < U.card) (ha : a 0 = 0) {j : ℕ} (hj : U.card + j ≤ 11) :
    (bundle u a z).coeff j = z * (face u a j).eval z := by
  rw [bundle_coeff u a z hj, Finset.sum_range_succ' _ 10, pick_low u a (by omega) hu, ha,
    coeff_zero, zero_mul, add_zero]
  change _ = z * (evalRingHom z) (face u a j)
  rw [face, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, map_pow]
  change _ = z * (eval z (C _) * eval z X ^ k)
  rw [eval_C, eval_X, pow_succ]
  ring

theorem paired (u : IntegralDual U) (v : IntegralDual V) {Q : Quad}
    {a b : Weights} (hs : RankSeries u v Q a b)
    (hu : U.card = 6) (hv : V.card = 3) {j : ℕ} (hj : j ≤ 4) (s : Side) :
    (face u a j).eval (Q.site s) + (sign s : F) * (face v b j).eval (Q.site s) = 0 := by
  have h := X_pow_dvd_iff.mp (hs.signed s) j (by omega)
  rw [coeff_add, coeff_C_mul, bundle_read u a _ (by omega) hs.first (by omega),
    bundle_read v b _ (by omega) hs.second (by omega), mul_left_comm (sign s : F),
    ← mul_add] at h
  have hz : Q.site s ≠ 0 := by
    cases s with
    | inl i => exact Q.pnz i
    | inr i => exact Q.mnz i
  exact (mul_eq_zero.mp h).resolve_left hz

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
