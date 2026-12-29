module

public import Cyc22DigitsLabelCentralFlatQuadSevenTiles

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

/-- Left array of eleven integer coefficient rows for sector-seven representative 01. -/
abbrev left01 : Array11 := literalWords
  ![![10,-10,-4,14,-14,8,0,-8,14,-14,4],
    ![10,-13,11,2,-10,5,0,-6,6,0,-5],
    ![6,16,-20,0,24,-22,8,-4,0,12,-20],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-18,5,6,-8,3,2,-4,3,-3,-4,18],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,18,-18,4,3,-3,4,-2,-3,8,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-16,-6,20,-12,0,4,-8,22,-24,0,20],
    ![13,-10,5,0,-6,6,0,-5,10,-2,-11]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 01. -/
abbrev right01 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-16,-5,17,-16,6,-5,6,6,-16,6,17],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-7,4,4,-7,4,4,-7,15,-18,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,-4,18,-15,7,-4,-4,7,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,16,-17,-6,16,-6,-6,5,-6,16,-17]]

theorem input01 : SitesOK tile01 := by decide +kernel

theorem inside01 : RowsOK tile01 left01 right01 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check01At0 : Selected tile01 left01 right01 0 := by decide +kernel

theorem check01At1 : Selected tile01 left01 right01 1 := by decide +kernel

theorem check01At2 : Selected tile01 left01 right01 2 := by decide +kernel

theorem check01At3 : Selected tile01 left01 right01 3 := by decide +kernel

theorem check01At4 : Selected tile01 left01 right01 4 := by decide +kernel

theorem check01At5 : Selected tile01 left01 right01 5 := by decide +kernel

theorem check01At6 : Selected tile01 left01 right01 6 := by decide +kernel

theorem check01At7 : Selected tile01 left01 right01 7 := by decide +kernel

theorem check01At8 : Selected tile01 left01 right01 8 := by decide +kernel

theorem check01At9 : Selected tile01 left01 right01 9 := by decide +kernel

theorem check01At10 : Selected tile01 left01 right01 10 := by decide +kernel

theorem accept01 : Ticket tile01 :=
  give_ticket input01 inside01
    (every_key (Selected tile01 left01 right01)
      check01At0 check01At1 check01At2 check01At3
      check01At4 check01At5 check01At6 check01At7
      check01At8 check01At9 check01At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 02. -/
abbrev left02 : Array11 := literalWords
  ![![4,-4,22,-26,8,16,0,-16,-8,26,-22],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,-13,-10,14,2,-15,5,5,5,-8,19],
    ![0,10,0,-6,-6,2,-2,6,6,0,-10],
    ![-7,-4,2,10,-3,6,3,-2,-10,0,5],
    ![4,7,-5,0,10,2,-3,-6,3,-10,-2],
    ![-10,0,10,0,-6,-6,2,-2,6,6,0],
    ![13,4,-19,8,-5,-5,-5,15,-2,-14,10],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 02. -/
abbrev right02 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-16,17,6,6,-16,17,-5,-5,-5,6,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![25,-8,-8,-8,3,-8,3,14,-8,-8,3],
    ![8,-25,-3,8,8,-14,-3,8,-3,8,8],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-17,16,5,-6,5,5,5,-17,16,-6,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input02 : SitesOK tile02 := by decide +kernel

theorem inside02 : RowsOK tile02 left02 right02 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check02At0 : Selected tile02 left02 right02 0 := by decide +kernel

theorem check02At1 : Selected tile02 left02 right02 1 := by decide +kernel

theorem check02At2 : Selected tile02 left02 right02 2 := by decide +kernel

theorem check02At3 : Selected tile02 left02 right02 3 := by decide +kernel

theorem check02At4 : Selected tile02 left02 right02 4 := by decide +kernel

theorem check02At5 : Selected tile02 left02 right02 5 := by decide +kernel

theorem check02At6 : Selected tile02 left02 right02 6 := by decide +kernel

theorem check02At7 : Selected tile02 left02 right02 7 := by decide +kernel

theorem check02At8 : Selected tile02 left02 right02 8 := by decide +kernel

theorem check02At9 : Selected tile02 left02 right02 9 := by decide +kernel

theorem check02At10 : Selected tile02 left02 right02 10 := by decide +kernel

theorem accept02 : Ticket tile02 :=
  give_ticket input02 inside02
    (every_key (Selected tile02 left02 right02)
      check02At0 check02At1 check02At2 check02At3
      check02At4 check02At5 check02At6 check02At7
      check02At8 check02At9 check02At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 03. -/
abbrev left03 : Array11 := literalWords
  ![![14,-14,4,6,-4,0,0,0,4,-6,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,10,-12,6,0,-6,12,-10,-4,10,-10],
    ![-2,1,-1,0,1,-1,2,-4,0,0,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,0,5,-2,0,-1,-6,6,1,0,2],
    ![0,5,-2,0,-1,-6,6,1,0,2,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,2,-4,0,0,4,-2,1,-1,0,1],
    ![-10,-4,10,-10,4,10,-12,6,0,-6,12],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 03. -/
abbrev right03 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,3,3,-8,3,3,-8,14,-8,-8,14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-4,7,-4,-4,7,-4,-4,7,-4,-4],
    ![4,-7,4,4,-7,4,4,-7,4,4,-7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,8,-14,8,8,-14,8,-3,-3,8,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input03 : SitesOK tile03 := by decide +kernel

theorem inside03 : RowsOK tile03 left03 right03 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check03At0 : Selected tile03 left03 right03 0 := by decide +kernel

theorem check03At1 : Selected tile03 left03 right03 1 := by decide +kernel

theorem check03At2 : Selected tile03 left03 right03 2 := by decide +kernel

theorem check03At3 : Selected tile03 left03 right03 3 := by decide +kernel

theorem check03At4 : Selected tile03 left03 right03 4 := by decide +kernel

theorem check03At5 : Selected tile03 left03 right03 5 := by decide +kernel

theorem check03At6 : Selected tile03 left03 right03 6 := by decide +kernel

theorem check03At7 : Selected tile03 left03 right03 7 := by decide +kernel

theorem check03At8 : Selected tile03 left03 right03 8 := by decide +kernel

theorem check03At9 : Selected tile03 left03 right03 9 := by decide +kernel

theorem check03At10 : Selected tile03 left03 right03 10 := by decide +kernel

theorem accept03 : Ticket tile03 :=
  give_ticket input03 inside03
    (every_key (Selected tile03 left03 right03)
      check03At0 check03At1 check03At2 check03At3
      check03At4 check03At5 check03At6 check03At7
      check03At8 check03At9 check03At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
