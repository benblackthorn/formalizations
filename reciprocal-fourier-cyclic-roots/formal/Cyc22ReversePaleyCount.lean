module

public import Cyc22ReversePaleyTwoColumn
public import Cyc22ReversePaleyThreeColumn

/-! The two exact unsymmetric row counts on the original ordered carrier. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

theorem eight_count (q : C22ProjectiveRoot) :
    (((other q).filter fun p => ¬ 6 < majority p.1).filter fun p =>
      paleyRows p.1 ∧ majority p.2 = 8).card = 24200 := by
  change (block q 8).card = _
  rw [product_size q (Or.inl rfl) choices twoColumn two_onto two_inj,choices_size]

theorem seven_count (q : C22ProjectiveRoot) :
    (((other q).filter fun p => ¬ 6 < majority p.1).filter fun p =>
      paleyRows p.1 ∧ majority p.2 = 7).card = 48400 := by
  change (block q 7).card = _
  rw [product_size q (Or.inr rfl) directed threeColumn three_onto three_inj,directed_card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
