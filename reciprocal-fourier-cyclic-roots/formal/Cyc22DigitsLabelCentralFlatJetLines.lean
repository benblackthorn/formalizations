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

private theorem rSym0 :
    RTest (sketch true) (rData true 0) := by decide

private theorem rSym1 :
    RTest (sketch true) (rData true 1) := by decide

private theorem rSym2 :
    RTest (sketch true) (rData true 2) := by decide

private theorem rSym (i : Fin 3) :
    RTest (sketch true) (rData true i) := by
  fin_cases i
  · exact rSym0
  · exact rSym1
  · exact rSym2

private theorem rSkew0 :
    RTest (sketch false) (rData false 0) := by decide

private theorem rSkew1 :
    RTest (sketch false) (rData false 1) := by decide

private theorem rSkew2 :
    RTest (sketch false) (rData false 2) := by decide

private theorem rSkew3 :
    RTest (sketch false) (rData false 3) := by decide

private theorem rSkew4 :
    RTest (sketch false) (rData false 4) := by decide

private theorem rSkew5 :
    RTest (sketch false) (rData false 5) := by decide

private theorem rSkew6 :
    RTest (sketch false) (rData false 6) := by decide

private theorem rSkew7 :
    RTest (sketch false) (rData false 7) := by decide

private theorem rSkew8 :
    RTest (sketch false) (rData false 8) := by decide

private theorem rSkew9 :
    RTest (sketch false) (rData false 9) := by decide

private theorem rSkew10 :
    RTest (sketch false) (rData false 10) := by decide

private theorem rSkew11 :
    RTest (sketch false) (rData false 11) := by decide

private theorem rSkew12 :
    RTest (sketch false) (rData false 12) := by decide

private theorem rSkew13 :
    RTest (sketch false) (rData false 13) := by decide

private theorem rSkew14 :
    RTest (sketch false) (rData false 14) := by decide

private theorem rSkew (i : Fin 15) :
    RTest (sketch false) (rData false i) := by
  fin_cases i
  · exact rSkew0
  · exact rSkew1
  · exact rSkew2
  · exact rSkew3
  · exact rSkew4
  · exact rSkew5
  · exact rSkew6
  · exact rSkew7
  · exact rSkew8
  · exact rSkew9
  · exact rSkew10
  · exact rSkew11
  · exact rSkew12
  · exact rSkew13
  · exact rSkew14

theorem r_checks (e : Bool) (i : Fin (nR e)) :
    RTest (sketch e) (rData e i) := by
  cases e
  · exact rSkew i
  · exact rSym i

theorem r_geometry (e : Bool) (i : Fin (nR e)) :
    RProof (frame e) (rData e i).keys (rData e i).loss (rData e i).onC :=
  ((sketch_honest e).row (r_checks e i)).1

theorem r_ways (e : Bool) (i : Fin (nR e)) :
    (rData e i).keys.card.choose 3 = (rData e i).ways :=
  ((sketch_honest e).row (r_checks e i)).2

/-- Different listed carriers have distinct labelled site sets. -/
theorem r_distinct (e : Bool) :
    Function.Injective (fun i => (rData e i).keys) := by
  intro i
  cases e <;> fin_cases i <;> decide

/-- In the symmetric frame each accepted R direction is
coordinate-supported. The asymmetric frame has no midpoint. -/
theorem sym_axis (i : Fin (nR true)) :
    let p := rData true i
    ∃ j : Fin 3, axle (ray (frame true) p.anchor p.peer) (basisSlot j) = 0 := by
  let p := rData true i
  change ∃ j : Fin 3, axle (ray (frame true) p.anchor p.peer) (basisSlot j) = 0
  have hh : ∃ j : Fin 3,
      flat3 (axle (zRay (sketch true) p.anchor p.peer) (zSlot j)) := by
    unfold p
    fin_cases i <;> decide
  obtain ⟨j,hj⟩ := hh
  refine ⟨j,?_⟩
  rw [← (sketch_honest true).line,← embed_slot,← embed_axle,embed_flat]
  exact hj

theorem skew_no_mid (i : Fin 3) :
    3*frame false i ≠ total (frame false) := by fin_cases i <;> decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
