module

public import Cyc22IntegralBuckets
public import Cyc22DigitsLabelCentralFlatStencil

/-! The translate-and-multiply trick removes the mass condition on an integral relation. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial CentralFold

/-- Coefficient-row pairing with powers of one plus the polynomial variable. -/
@[expose] noncomputable def bucketSum : CoeffRow →+ F[X] :=
  pairWith (fun i => (1 + X : F[X]) ^ i.val)

theorem buckets (q : C22ProjectiveRoot) (P : ℤ[X]) :
    ∃ a : CoeffRow, massAt a = atInt (1 : ℤ) P ∧
      priceAt q 1 a = atInt (capWave q 1) P ∧
      (X : F[X]) ^ 11 ∣ atInt (1 + X : F[X]) P - bucketSum a := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a, ha, ea, da⟩ := hP
    obtain ⟨b, hb, eb, db⟩ := hQ
    refine ⟨a + b, ?_, ?_, ?_⟩
    · rw [map_add, ha, hb, map_add]
    · rw [map_add, ea, eb, map_add]
    · rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add da db
  | monomial n c =>
    refine ⟨c • spot (n : F), ?_, ?_, ?_⟩
    · rw [massAt, map_zsmul, pair_spot, zsmul_eq_mul, Int.cast_id,
        ← C_mul_X_pow_eq_monomial, map_mul, atInt_C, map_pow, variable_at, one_pow,
        Int.cast_id]
    · rw [priceAt, map_zsmul, pair_spot, one_mul, zsmul_eq_mul,
        ← C_mul_X_pow_eq_monomial, map_mul, atInt_C, map_pow, variable_at, wave_pow]
    · rw [bucketSum, map_zsmul, pair_spot, zsmul_eq_mul,
        ← C_mul_X_pow_eq_monomial, map_mul, atInt_C, map_pow, variable_at, ← mul_sub]
      exact dvd_mul_of_dvd_right (residue_power n) _

theorem divided_annul (q : C22ProjectiveRoot) {P : ℤ[X]}
    (hz : atInt (capWave q 1 - 1) P = 0) :
    (X : F[X]) ^ 10 ∣ atInt (X : F[X]) P := by
  obtain ⟨a, h, e, d⟩ := buckets q (translated P)
  rw [shift_value, sub_self, zero_mul] at h
  rw [shift_value, hz, mul_zero] at e
  have m : massAt a = massAt 0 := h.trans (map_zero _).symm
  have ha : a = 0 :=
    (price_exact q (show (1 : F) ≠ 0 by decide) m).mp (e.trans (map_zero _).symm)
  rw [ha, map_zero, sub_zero, shift_value, show (1 + X : F[X]) - 1 = X by ring] at d
  apply (mul_dvd_mul_iff_left (show (X : F[X]) ≠ 0 from X_ne_zero)).mp
  rw [← pow_succ']
  exact d

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
