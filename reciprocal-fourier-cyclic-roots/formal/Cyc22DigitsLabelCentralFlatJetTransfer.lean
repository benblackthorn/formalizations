module

import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22DigitsLabelCentralFlatJetPlainGate

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming low_zero_of_mass_price → coin_zero

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Subtract the uniform row with exactly the required mass.
Scaling by eleven first avoids any integer division. -/
abbrev centeredWord (a : CoeffRow) : CoeffRow :=
  multiple 11 a - multiple (massAt a) (fun _ => 1)

variable (q : C22ProjectiveRoot)

theorem zero_word_mass (a : CoeffRow) : massAt (centeredWord a) = 0 := by
  have hh : massAt (fun _ => 1) = 11 := by
    rw [massAt,pair_eval]
    simp [ZMod.card]
  rw [centeredWord,map_sub,mass_multiple,mass_multiple,hh]
  ring

theorem uniform_price {k : F} (hk : k ≠ 0) : priceAt q k (fun _ => 1) = 0 := by
  rw [priceAt,pair_eval]
  simp only [Int.cast_one,one_mul]
  simpa only [mul_comm] using capWave_sum q hk

theorem centered_value (a : CoeffRow) {k : F} (hk : k ≠ 0) :
    priceAt q k (centeredWord a) = 11 * priceAt q k a := by
  have he (n : ℤ) (b : CoeffRow) : priceAt q k (multiple n b) = (n : ℂ) * priceAt q k b :=
    multiple_at _ n b
  rw [centeredWord,map_sub,he,he,uniform_price q hk,mul_zero,sub_zero]; norm_num

/-- A zero integral price remains zero on changing the unit.
The underlying word need not vanish and may have nonzero mass. -/
theorem transfer {a : CoeffRow} (h : priceAt q 1 a = 0) {k : F} (hk : k ≠ 0) :
    priceAt q k a = 0 := by
  have hc : centeredWord a = 0 :=
    coin_zero q (zero_word_mass a) (by rw [centered_value q a one_ne_zero,h,mul_zero])
  have hv := centered_value q a hk
  rw [hc,map_zero] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left (by norm_num)

theorem product_price (k : F) (a b : CoeffRow) :
    priceAt q k (conv a b) = priceAt q k a * priceAt q k b :=
  character_product (fun i => capWave q (k*i)) (fun i j => by rw [mul_add,capWave_add]) a b

theorem square_key {k : F} (hk : k^5 = 1) : k ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide : 5 ≠ 0)] at hk
  exact zero_ne_one hk

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
