module

public import Cyc22DigitsLabelCentralFlatJetLagA
public import Cyc22DigitsLabelCentralFlatJetLagB
public import Cyc22DigitsLabelCentralFlatJetLagC

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem rim_measured (i : Fin 14) : rimValue i = rimLag i := by
  fin_cases i
  · exact lagR0
  · exact lagR1
  · exact lagR2
  · exact lagR3
  · exact lagR4
  · exact lagR5
  · exact lagR6
  · exact lagR7
  · exact lagR8
  · exact lagR9
  · exact lagR10
  · exact lagR11
  · exact lagR12
  · exact lagR13

theorem bend_measured (i : Fin 2) : bendValue i = 1 := by
  fin_cases i
  · exact lagB0
  · exact lagB1

theorem rim_blocked (q : C22ProjectiveRoot) (i : Fin 14) :
    signedBorder (rims i).1 (straight 1) (straight (rims i).2) 0 1 ≠ 0 :=
  fun e => rim_nonzero i ((rim_measured i).symm.trans (lag_needed q e))

theorem bend_blocked (q : C22ProjectiveRoot) (i : Fin 2) :
    signedBorder (bends i) skewBase skewBase 0 1 ≠ 0 :=
  fun e => one_ne_zero ((bend_measured i).symm.trans (lag_needed q e))

theorem delay_blocked (q : C22ProjectiveRoot) (e : Bool) :
    signedBorder delayed (displaced e) (mirror1 (displaced e)) 0 1 ≠ 0 := by
  intro he
  have hh : delayValue e = 0 := lag_needed q he
  cases e
  · exact one_ne_zero (lagD1.symm.trans hh)
  exact (by decide : (-4 : ℤ) ≠ 0) (lagD0.symm.trans hh)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
