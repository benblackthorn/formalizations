module

public import Cyc22DigitsLabelCentralFlatJetSwatch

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

private theorem cSym0 :
    CTest (sketch true) (cData true 0) := by decide

private theorem cSym1 :
    CTest (sketch true) (cData true 1) := by decide

private theorem cSym2 :
    CTest (sketch true) (cData true 2) := by decide

private theorem cSym3 :
    CTest (sketch true) (cData true 3) := by decide

private theorem cSym4 :
    CTest (sketch true) (cData true 4) := by decide

private theorem cSym5 :
    CTest (sketch true) (cData true 5) := by decide

private theorem cSym (i : Fin 6) :
    CTest (sketch true) (cData true i) := by
  fin_cases i
  · exact cSym0
  · exact cSym1
  · exact cSym2
  · exact cSym3
  · exact cSym4
  · exact cSym5

private theorem cSkew0 :
    CTest (sketch false) (cData false 0) := by decide

private theorem cSkew1 :
    CTest (sketch false) (cData false 1) := by decide

private theorem cSkew2 :
    CTest (sketch false) (cData false 2) := by decide

private theorem cSkew (i : Fin 3) :
    CTest (sketch false) (cData false i) := by
  fin_cases i
  · exact cSkew0
  · exact cSkew1
  · exact cSkew2

theorem c_checks (e : Bool) (i : Fin (nC e)) :
    CTest (sketch e) (cData e i) := by
  cases e
  · exact cSkew i
  · exact cSym i

theorem c_geometry (e : Bool) (i : Fin (nC e)) :
    CProof (frame e) (cData e i).keys (cData e i).loss :=
  ((sketch_honest e).column (c_checks e i)).1

theorem c_ways (e : Bool) (i : Fin (nC e)) :
    (cData e i).keys.card.choose 3 = (cData e i).ways :=
  ((sketch_honest e).column (c_checks e i)).2

/-- Different listed carriers have distinct labelled site sets. -/
theorem c_distinct (e : Bool) :
    Function.Injective (fun i => (cData e i).keys) := by
  intro i
  cases e <;> fin_cases i <;> decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
