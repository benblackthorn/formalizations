module

public import Cyc22PaleyEightNoSpareDisjoint

/-! The two by two price obstruction at the two missing row residues. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

open CentralFold EightField.NoSpare

/-- Character evaluated at the negative product of two residues. -/
@[expose] noncomputable def wave (q : C22ProjectiveRoot) (a u : F) : ℂ :=
  capWave q (-(u * a))

/-- Two-by-two determinant of the negative-frequency waves. -/
@[expose] noncomputable def det (q : C22ProjectiveRoot) (a b u v : F) : ℂ :=
  wave q a u * wave q b v - wave q a v * wave q b u

/-- Exponent contributed by a pair of negative-frequency factors. -/
@[expose] def exponent (a b u v : F) : F := -(u * a) + -(v * b)

theorem exponent_ne {a b u v : F} (hab : a ≠ b) (huv : u ≠ v) :
    exponent a b u v ≠ exponent a b v u := by
  intro he
  apply mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr huv)
  calc
    _ = exponent a b u v - exponent a b v u := by unfold exponent; ring
    _ = 0 := sub_eq_zero.mpr he

/-- Signed difference of the two determinant exponent indicators. -/
@[expose] noncomputable def priceRow (a b u v : F) : CoeffRow :=
  spot (exponent a b u v) - spot (exponent a b v u)

theorem mass_det (a b u v : F) : massAt (priceRow a b u v) = 0 := by
  rw [priceRow, massAt, map_sub, pair_spot, pair_spot, sub_self]

theorem price_det (q : C22ProjectiveRoot) (a b u v : F) :
    priceAt q 1 (priceRow a b u v) = det q a b u v := by
  rw [priceRow, priceAt, map_sub, pair_spot, pair_spot, one_mul, one_mul]
  unfold det wave exponent
  rw [capWave_add, capWave_add]

theorem cost_det (q : C22ProjectiveRoot) (z : ℂ) (a b u v : F) :
    Cost q z (z * det q a b u v) :=
  ⟨priceRow a b u v, mass_det a b u v, by rw [price_det]⟩

theorem cost_zero (q : C22ProjectiveRoot) (z : ℂ) : Cost q z 0 :=
  ⟨0, map_zero _, by rw [map_zero, mul_zero]⟩

/-- Look at the first exponent of 11 times the determinant, not a chosen residual prime. -/
theorem odd_det (q : C22ProjectiveRoot) {a b u v : F} (hab : a ≠ b) (huv : u ≠ v)
    {r : CoeffRow} (hr : massAt r = 0) (he : 11 * det q a b u v = 2 * priceAt q 1 r) :
    False := by
  have hm : massAt ((11 : ℕ) • priceRow a b u v) = massAt ((2 : ℕ) • r) := by
    rw [map_nsmul, map_nsmul, mass_det, hr, smul_zero, smul_zero]
  have eq := (price_exact q (show (1 : F) ≠ 0 by decide) hm).mp (by
    rw [map_nsmul, map_nsmul, price_det, nsmul_eq_mul, nsmul_eq_mul]
    simpa only [Nat.cast_ofNat] using he)
  have h := congrFun eq (exponent a b u v)
  have hn := (exponent_ne hab huv).symm
  simp only [Pi.smul_apply] at h
  simp only [nsmul_eq_mul, priceRow, Pi.sub_apply, spot, ite_true, ite_eq_right hn,
    sub_zero, mul_one, Nat.cast_ofNat] at h
  omega

theorem impossible_price (q : C22ProjectiveRoot) {a b u v : F}
    (hab : a ≠ b) (huv : u ≠ v) {z t : ℂ} (hz : z ≠ 0) (ht : z = 2 * t)
    (hc : Cost q z (11 * det q a b u v * t)) : False := by
  obtain ⟨r, hr, he⟩ := hc
  apply odd_det q hab huv hr
  apply mul_right_cancel₀ hz
  calc
    _ = 2 * (11 * det q a b u v * t) := by rw [ht]; ring
    _ = _ := by rw [he]; ring

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
