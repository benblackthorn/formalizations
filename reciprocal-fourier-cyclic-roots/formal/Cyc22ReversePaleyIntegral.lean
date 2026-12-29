module

public import Cyc22ReversePaleyWords

/-! An integer row of zero mass cannot hide in the second actual hole. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open CentralFold

attribute [local instance] primeFact

theorem mass_row (f : CoeffRow) : massAt f = ∑ x : F, f x := by
  simp [massAt,pair_eval]

theorem anchored_row (q : C22ProjectiveRoot) (k : F) (f : CoeffRow) :
    priceAt q (-(2*k)) f = price (fun e => (f e : ℂ)) (anchor q k) := by
  simp only [priceAt,pair_eval,price,anchor,phase,SevenField.FiveSide.chi,neg_mul,mul_neg]

theorem anchored_cancel (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0)
    (f : CoeffRow) (h : price (fun e => (f e : ℂ)) 1 = 0)
    (a : price (fun e => (f e : ℂ)) (anchor q k) = 0) : f = 0 := by
  have hm : massAt f = massAt 0 := by
    rw [map_zero,mass_row]
    simp [price] at h
    exact_mod_cast h
  apply (price_exact q (neg_ne_zero.mpr (twice_live hk)) hm).mp
  rw [map_zero,anchored_row,a]

theorem anchor_injective (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) :
    Function.Injective (anchor q k) := by
  intro x y h
  have hm : massAt (spot x) = massAt (spot y) := by
    rw [massAt,pair_spot,pair_spot]
  have he : priceAt q (-(2*k)) (spot x) = priceAt q (-(2*k)) (spot y) := by
    rw [priceAt,pair_spot,pair_spot,neg_mul,neg_mul]
    simpa only [anchor,phase,SevenField.FiveSide.chi,mul_neg] using h
  have j := congrFun ((price_exact q (neg_ne_zero.mpr (twice_live hk)) hm).mp he) y
  by_contra hn
  simp [spot,hn] at j

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
