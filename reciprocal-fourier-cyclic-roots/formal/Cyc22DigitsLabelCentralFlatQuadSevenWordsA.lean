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

/-- Left array of eleven integer coefficient rows for sector-seven representative A. -/
abbrev leftA : Array11 := literalWords
  ![![0,10,-6,-1,6,-4,5,3,-7,0,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-4,-4,8,-10,10,-18,18,-12,4,2,6],
    ![-2,5,-9,2,-4,-3,-4,6,-4,12,1],
    ![-6,2,-6,4,0,-6,-2,2,-4,14,2],
    ![3,-1,3,-2,0,3,1,-1,2,-7,-1],
    ![8,2,-8,-8,16,-10,-6,-2,16,-4,-4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-10,-3,7,4,5,-6,10,-7,-7,5,2]]

/-- Right array of eleven integer coefficient rows for sector-seven representative A. -/
abbrev rightA : Array11 := literalWords
  ![![0,0,0,-11,22,-22,11,-11,11,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,11,-11,0,22,-11,0,0,0,0,-11],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-11,-11,11,0,0,-11,11,-11,0,11,11],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,11,-11,0,-11,0,0,11,-11,11,0]]

theorem inputA : SitesOK tileA := by decide +kernel

theorem insideA : RowsOK tileA leftA rightA 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem checkAAt0 : Selected tileA leftA rightA 0 := by decide +kernel

theorem checkAAt1 : Selected tileA leftA rightA 1 := by decide +kernel

theorem checkAAt2 : Selected tileA leftA rightA 2 := by decide +kernel

theorem checkAAt3 : Selected tileA leftA rightA 3 := by decide +kernel

theorem checkAAt4 : Selected tileA leftA rightA 4 := by decide +kernel

theorem checkAAt5 : Selected tileA leftA rightA 5 := by decide +kernel

theorem checkAAt6 : Selected tileA leftA rightA 6 := by decide +kernel

theorem checkAAt7 : Selected tileA leftA rightA 7 := by decide +kernel

theorem checkAAt8 : Selected tileA leftA rightA 8 := by decide +kernel

theorem checkAAt9 : Selected tileA leftA rightA 9 := by decide +kernel

theorem checkAAt10 : Selected tileA leftA rightA 10 := by decide +kernel

theorem acceptA : Ticket tileA :=
  give_ticket inputA insideA
    (every_key (Selected tileA leftA rightA)
      checkAAt0 checkAAt1 checkAAt2 checkAAt3
      checkAAt4 checkAAt5 checkAAt6 checkAAt7
      checkAAt8 checkAAt9 checkAAt10)

/-- Left array of eleven integer coefficient rows for sector-seven representative B. -/
abbrev leftB : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![3,-3,-5,5,2,-6,0,6,-2,-5,5],
    ![2,-2,2,8,-1,-9,0,9,1,-8,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-10,10,-4,-10,12,-6,0,6,-12,10,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-8,8,-2,-2,0,-4,0,4,0,2,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![12,-12,-2,0,-4,10,0,-10,4,0,2],
    ![-8,8,-1,-8,3,4,0,-4,-3,8,1],
    ![-2,2,1,-4,-1,11,0,-11,1,4,-1]]

/-- Right array of eleven integer coefficient rows for sector-seven representative B. -/
abbrev rightB : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-11,11,11,-11,0,0,0,0,0,11,-11],
    ![0,0,0,0,-11,11,0,-11,11,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,-11,0,11,0,0,0,-11,0,11],
    ![0,0,-11,0,11,-11,0,11,-11,0,11]]

theorem inputB : SitesOK tileB := by decide +kernel

theorem insideB : RowsOK tileB leftB rightB 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem checkBAt0 : Selected tileB leftB rightB 0 := by decide +kernel

theorem checkBAt1 : Selected tileB leftB rightB 1 := by decide +kernel

theorem checkBAt2 : Selected tileB leftB rightB 2 := by decide +kernel

theorem checkBAt3 : Selected tileB leftB rightB 3 := by decide +kernel

theorem checkBAt4 : Selected tileB leftB rightB 4 := by decide +kernel

theorem checkBAt5 : Selected tileB leftB rightB 5 := by decide +kernel

theorem checkBAt6 : Selected tileB leftB rightB 6 := by decide +kernel

theorem checkBAt7 : Selected tileB leftB rightB 7 := by decide +kernel

theorem checkBAt8 : Selected tileB leftB rightB 8 := by decide +kernel

theorem checkBAt9 : Selected tileB leftB rightB 9 := by decide +kernel

theorem checkBAt10 : Selected tileB leftB rightB 10 := by decide +kernel

theorem acceptB : Ticket tileB :=
  give_ticket inputB insideB
    (every_key (Selected tileB leftB rightB)
      checkBAt0 checkBAt1 checkBAt2 checkBAt3
      checkBAt4 checkBAt5 checkBAt6 checkBAt7
      checkBAt8 checkBAt9 checkBAt10)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
