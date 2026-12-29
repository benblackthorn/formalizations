module

public import Cyc22DigitsLabelCentralFlatQuadCalibrate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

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

/-- Sum of unit pulses over all eleven residues. -/
abbrev uniform : CoeffRow := ∑ x : F, spot x

theorem uniform_price (q : C22ProjectiveRoot) : priceAt q 1 uniform = 0 := by
  simpa only [priceAt,uniform,map_sum,pair_spot,one_mul,mul_one] using
    (capWave_sum q (t := 1) one_ne_zero)

theorem uniform_mass : massAt uniform = 11 := by
  simp only [uniform,massAt,map_sum,pair_spot,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_one]; rfl

/-- Coefficient row with its integer mean multiple of the uniform row removed. -/
abbrev balanced (a : CoeffRow) : CoeffRow := a - multiple (massAt a / 11) uniform

theorem balanced_price (q : C22ProjectiveRoot) (a : CoeffRow) :
    priceAt q 1 (balanced a) = priceAt q 1 a := by
  rw [balanced,map_sub,price_multiple,uniform_price,mul_zero,sub_zero]

theorem jet_mass (a : CoeffRow) : jet a 0 = (massAt a : F) := by
  simp only [jet,sample,massAt,pair_eval,pow_zero,mul_one,Int.cast_sum,Int.cast_id,
    Nat.factorial_zero,Nat.cast_one,div_one]

theorem balanced_mass (h : jet a 0 = 0) : massAt (balanced a) = 0 := by
  rw [jet_mass,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have he : (11 : ℤ) ∣ massAt a := h
  rw [balanced,map_sub,mass_multiple,uniform_mass,Int.ediv_mul_cancel he,sub_self]

/-- Sum of point masses on the first n integer positions modulo eleven. -/
abbrev segment (n : ℕ) : CoeffRow :=
  ∑ k ∈ Finset.range n, spot (k : F)

theorem segment_price (q : C22ProjectiveRoot) (n : ℕ) :
    priceAt q 1 (segment n) * priceAt q 1 dash = capWave q (n : F) - 1 := by
  induction n with
  | zero => simp only [segment,Finset.range_zero,Finset.sum_empty,map_zero,zero_mul,
      Nat.cast_zero,capWave_zero,sub_self]
  | succ n ih =>
    rw [show segment (n+1) = segment n + spot (n : F) by
      unfold segment; rw [Finset.sum_range_succ],
      map_add,add_mul,ih,Nat.cast_succ,capWave_add,dash_price]
    simp only [priceAt,pair_spot,one_mul]
    ring

/-- Sum of initial segments weighted by balanced coefficients. -/
abbrev primitiveRow (a : CoeffRow) :=
  ∑ x : F, multiple (balanced a x) (segment x.val)

theorem primitive_price (q : C22ProjectiveRoot) (h : jet a 0 = 0) :
    priceAt q 1 (primitiveRow a) * priceAt q 1 dash = priceAt q 1 a := by
  calc
    _ = ∑ x : F, (balanced a x : ℂ)*(capWave q x-1) := by
      rw [primitiveRow,map_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by
        rw [price_multiple,mul_assoc,segment_price,ZMod.natCast_zmod_val]
    _ = priceAt q 1 (balanced a) - (massAt (balanced a) : ℂ) := by
      simp only [priceAt,massAt,pair_eval,one_mul,mul_sub,mul_one,Finset.sum_sub_distrib,
        Int.cast_sum,Int.cast_id]
    _ = _ := by rw [balanced_price,balanced_mass h,Int.cast_zero,sub_zero]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
