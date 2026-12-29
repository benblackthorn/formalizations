module

import Cyc22SixSingleCircle
public import Cyc22RestCharacter

/-! Complete character periods and the two identities controlling coefficient symmetry. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming even_neg → pair_opposite

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi_zero → w_zero

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming evenWave → pair

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → w
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_inj

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {u : F}

theorem period (hu : u ≠ 0) :
    1 + pair q u 1 + pair q u 2 + pair q u 3 + pair q u 4 + pair q u 5 = 0 := by
  let L := 1 + pair q u 1 + pair q u 2 + pair q u 3 + pair q u 4 + pair q u 5
  have he : w q u 1 * L = L := by
    unfold L pair
    simp only [mul_add, mul_one, w_mul, add_neg_cancel, w_zero]
    rw [show (1 : F)+1 = 2 by ring, show (1 : F)+2 = 3 by ring,
      show (1 : F)+3 = 4 by ring, show (1 : F)+4 = 5 by ring,
      show (1 : F)+5 = -5 by decide, show (1 : F) + -2 = -1 by ring,
      show (1 : F) + -3 = -2 by ring, show (1 : F) + -4 = -3 by ring,
      show (1 : F) + -5 = -4 by ring]
    ring
  have hn : w q u 1 ≠ 1 := by
    intro hh
    rw [w, mul_one, ← capWave_zero q] at hh
    exact hu (wave_inj q hh)
  have hz : (w q u 1 - 1) * L = 0 := by rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

theorem cross_pair (u : F) : sum3 q u * sum3 q (-u) =
    3 + pair q u 1 + pair q u 4 + pair q u 5 := by
  unfold sum3 pair
  simp only [w_neg, neg_neg, add_mul, mul_add, w_mul, add_neg_cancel, neg_add_cancel, w_zero]
  rw [show (1 : F) + -2 = -1 by ring, show (2 : F) + -1 = 1 by ring,
    show (1 : F)+3 = 4 by ring, show (2 : F)+3 = 5 by ring,
    show (-3 : F) + -1 = -4 by ring, show (-3 : F) + -2 = -5 by ring]
  ring

theorem period_mul (hu : u ≠ 0) :
    (1 + pair q u 4)*(1 + (sum3 q u + sum3 q (-u))) = -1 := by
  rw [pair_sum]
  have he := period q hu
  calc
    _ = 2*(1 + pair q u 1 + pair q u 2 + pair q u 3 + pair q u 4 + pair q u 5)-1 := by
      rw [add_mul, one_mul, mul_add, mul_one, mul_add, mul_add,
        pair_product, pair_product, pair_product]
      rw [show (4 : F)+1 = 5 by ring, show (4 : F)-1 = 3 by ring,
        show (4 : F)+2 = -5 by decide, show (4 : F)-2 = 2 by ring,
        show (4 : F)+3 = -4 by decide, show (4 : F)-3 = 1 by ring,
        pair_opposite, pair_opposite]
      ring
    _ = _ := by rw [he]; ring

theorem first_relation (hu : u ≠ 0) :
    (sum3 q u + sum3 q (-u) + pair q u 5)*(1 + (sum3 q u + sum3 q (-u))) = 1 := by
  have he : sum3 q u + sum3 q (-u) + pair q u 5 = -(1 + pair q u 4) := by
    rw [pair_sum]
    calc
      _ = (1 + pair q u 1 + pair q u 2 + pair q u 3 + pair q u 4 + pair q u 5) -
          (1 + pair q u 4) := by ring
      _ = _ := by rw [period q hu, zero_sub]
  rw [he, neg_mul, period_mul q hu, neg_neg]

theorem second_relation (hu : u ≠ 0) :
    sum3 q u * sum3 q (-u) + (sum3 q u + sum3 q (-u)) = pair q u 5 ^ 2 := by
  have ht : pair q u 5 ^ 2 = pair q u 1 + 2 := by
    rw [sq, pair_product, show (5 : F)+5 = -1 by decide, pair_opposite, sub_self]
    have hz : pair q u 0 = 2 := by rw [pair, neg_zero, w_zero]; ring
    rw [hz]
  rw [ht, cross_pair, pair_sum]
  calc
    _ = pair q u 1 + 2 +
        (1 + pair q u 1 + pair q u 2 + pair q u 3 + pair q u 4 + pair q u 5) := by ring
    _ = _ := by rw [period q hu, add_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
