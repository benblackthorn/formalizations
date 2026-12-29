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

/-- Left array of eleven integer coefficient rows for sector-seven representative 31. -/
abbrev left31 : Array11 := literalWords
  ![![0,0,18,2,-12,-10,0,10,12,-2,-18],
    ![0,9,-5,-6,-2,-1,11,4,-8,-11,9],
    ![-12,-4,2,-8,18,0,-10,-4,4,0,14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![10,-7,5,-5,0,2,5,-9,8,-6,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![7,-10,3,6,-8,9,-5,-2,0,5,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,12,-14,0,-4,4,10,0,-18,8,-2],
    ![-9,0,-9,11,8,-4,-11,1,2,6,5]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 31. -/
abbrev right31 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![10,-1,-1,-12,10,-1,-1,10,-12,-1,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,3,3,3,-8,14,-19,3,14,-8,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,8,-3,8,-14,-3,19,-14,8,-3,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,-10,1,1,12,-10,1,1,-10,12,1]]

theorem input31 : SitesOK tile31 := by decide +kernel

theorem inside31 : RowsOK tile31 left31 right31 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check31At0 : Selected tile31 left31 right31 0 := by decide +kernel

theorem check31At1 : Selected tile31 left31 right31 1 := by decide +kernel

theorem check31At2 : Selected tile31 left31 right31 2 := by decide +kernel

theorem check31At3 : Selected tile31 left31 right31 3 := by decide +kernel

theorem check31At4 : Selected tile31 left31 right31 4 := by decide +kernel

theorem check31At5 : Selected tile31 left31 right31 5 := by decide +kernel

theorem check31At6 : Selected tile31 left31 right31 6 := by decide +kernel

theorem check31At7 : Selected tile31 left31 right31 7 := by decide +kernel

theorem check31At8 : Selected tile31 left31 right31 8 := by decide +kernel

theorem check31At9 : Selected tile31 left31 right31 9 := by decide +kernel

theorem check31At10 : Selected tile31 left31 right31 10 := by decide +kernel

theorem accept31 : Ticket tile31 :=
  give_ticket input31 inside31
    (every_key (Selected tile31 left31 right31)
      check31At0 check31At1 check31At2 check31At3
      check31At4 check31At5 check31At6 check31At7
      check31At8 check31At9 check31At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 32. -/
abbrev left32 : Array11 := literalWords
  ![![-8,8,-4,10,-6,2,0,-2,6,-10,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![16,6,-7,-11,17,1,-14,6,7,1,-22],
    ![0,-2,2,0,2,-4,-8,0,8,4,-2],
    ![-10,-6,-1,11,-8,3,6,-4,-10,5,14],
    ![6,10,-14,-5,10,4,-6,-3,8,-11,1],
    ![2,0,2,-4,-8,0,8,4,-2,0,-2],
    ![-6,-16,22,-1,-7,-6,14,-1,-17,11,7],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 32. -/
abbrev right32 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-6,-6,5,5,-17,5,16,-6,-17,5,16],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![8,8,-3,-3,8,-3,-14,8,8,-3,-14],
    ![-8,-8,14,3,-8,-8,14,3,-8,3,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![6,6,-16,-5,17,6,-16,-5,17,-5,-5],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem input32 : SitesOK tile32 := by decide +kernel

theorem inside32 : RowsOK tile32 left32 right32 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check32At0 : Selected tile32 left32 right32 0 := by decide +kernel

theorem check32At1 : Selected tile32 left32 right32 1 := by decide +kernel

theorem check32At2 : Selected tile32 left32 right32 2 := by decide +kernel

theorem check32At3 : Selected tile32 left32 right32 3 := by decide +kernel

theorem check32At4 : Selected tile32 left32 right32 4 := by decide +kernel

theorem check32At5 : Selected tile32 left32 right32 5 := by decide +kernel

theorem check32At6 : Selected tile32 left32 right32 6 := by decide +kernel

theorem check32At7 : Selected tile32 left32 right32 7 := by decide +kernel

theorem check32At8 : Selected tile32 left32 right32 8 := by decide +kernel

theorem check32At9 : Selected tile32 left32 right32 9 := by decide +kernel

theorem check32At10 : Selected tile32 left32 right32 10 := by decide +kernel

theorem accept32 : Ticket tile32 :=
  give_ticket input32 inside32
    (every_key (Selected tile32 left32 right32)
      check32At0 check32At1 check32At2 check32At3
      check32At4 check32At5 check32At6 check32At7
      check32At8 check32At9 check32At10)

/-- Left array of eleven integer coefficient rows for sector-seven representative 33. -/
abbrev left33 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,4,7,-15,6,6,-13,17,-12,1,3],
    ![4,0,-4,-14,8,12,-8,8,-12,-8,14],
    ![-16,6,0,12,0,-12,0,-6,16,2,-2],
    ![-3,11,-6,8,-17,3,9,8,-15,2,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-8,0,8,-2,-4,6,-12,12,-6,4],
    ![9,3,-2,2,1,-8,5,-7,19,-8,-14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![8,-16,5,-1,4,3,1,-8,-8,17,-5]]

/-- Right array of eleven integer coefficient rows for sector-seven representative 33. -/
abbrev right33 : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-12,10,-1,-1,10,-12,-1,-1,10,-1,-1],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![3,-19,14,-8,3,3,3,-8,3,-8,14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![19,-3,-14,8,-3,8,-3,-3,-3,8,-14],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-10,12,1,1,-10,1,1,12,-10,1,1]]

theorem input33 : SitesOK tile33 := by decide +kernel

theorem inside33 : RowsOK tile33 left33 right33 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem check33At0 : Selected tile33 left33 right33 0 := by decide +kernel

theorem check33At1 : Selected tile33 left33 right33 1 := by decide +kernel

theorem check33At2 : Selected tile33 left33 right33 2 := by decide +kernel

theorem check33At3 : Selected tile33 left33 right33 3 := by decide +kernel

theorem check33At4 : Selected tile33 left33 right33 4 := by decide +kernel

theorem check33At5 : Selected tile33 left33 right33 5 := by decide +kernel

theorem check33At6 : Selected tile33 left33 right33 6 := by decide +kernel

theorem check33At7 : Selected tile33 left33 right33 7 := by decide +kernel

theorem check33At8 : Selected tile33 left33 right33 8 := by decide +kernel

theorem check33At9 : Selected tile33 left33 right33 9 := by decide +kernel

theorem check33At10 : Selected tile33 left33 right33 10 := by decide +kernel

theorem accept33 : Ticket tile33 :=
  give_ticket input33 inside33
    (every_key (Selected tile33 left33 right33)
      check33At0 check33At1 check33At2 check33At3
      check33At4 check33At5 check33At6 check33At7
      check33At8 check33At9 check33At10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
