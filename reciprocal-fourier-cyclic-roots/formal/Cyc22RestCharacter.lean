module

public import Cyc22PaleySevenFiveEven
public import Cyc22PaleySevenFiveScale
public import Cyc22RestExclusion

/-! Abstract labels and a character with arbitrary nonzero dilation. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi_zero → w_zero

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming evenWave → pair

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Three seed offsets one, two and negative three. -/
@[expose] def pole : Keys := {1,2,-3}
/-- Pair of doubled seed residues at plus and minus five. -/
@[expose] def doubled : Keys := {5,-5}
/-- Five column offsets obtained by adjoining the doubled pair. -/
@[expose] def plus : Keys := pole ∪ doubled
/-- Three offsets in the smaller seed row block. -/
@[expose] def less : Keys := {0,1,-1}
/-- Six offsets in the larger seed row block. -/
@[expose] def more : Keys := less ∪ {2,3,6}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → w

/-- Wave sum over the three pole offsets. -/
@[expose] noncomputable def sum3 (q : C22ProjectiveRoot) (u : F) : ℂ :=
  w q u 1 + w q u 2 + w q u (-3)

variable (q : C22ProjectiveRoot) (u : F)

theorem w_mul (r s : F) : w q u r * w q u s = w q u (r+s) := by
  unfold w
  rw [mul_add, capWave_add]

theorem w_neg (r : F) : w q (-u) r = w q u (-r) := by
  unfold w
  rw [neg_mul, mul_neg]

theorem w_cancel (r : F) : w q u r * w q u (-r) = 1 := by
  rw [w_mul, add_neg_cancel, w_zero]

theorem pair_neg (r : F) : pair q (-u) r = pair q u r := by
  unfold pair
  rw [w_neg, w_neg, neg_neg, add_comm]

theorem pair_product (r s : F) :
    pair q u r * pair q u s = pair q u (r+s) + pair q u (r-s) := by
  unfold pair
  rw [add_mul, mul_add, mul_add, w_mul, w_mul, w_mul, w_mul]
  rw [show -r+s = -(r-s) by ring, show -r + -s = -(r+s) by ring, sub_eq_add_neg]
  ring

theorem pair_sum :
    sum3 q u + sum3 q (-u) = pair q u 1 + pair q u 2 + pair q u 3 := by
  simp only [sum3, pair, w_neg, neg_neg]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
