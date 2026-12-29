module

public import Cyc22DigitsLabelCentralFlatQuadSevenCertificate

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

/-- IDs 01 to 39, then the unstarred A and B. All five sets are
literal in order R,H,N,Y,T; a standalone A in the ID marks
a shifted case and is not the digit ten. -/
abbrev tile01 : Tile := ⟨{0,2},{1,5},{6,9,10},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 02. -/
abbrev tile02 : Tile := ⟨{0,5},{1,2},{4,7,10},{3,5,6,8},{1,2,9,10}⟩
/-- Five sets of residues specifying the sector-seven representative 03. -/
abbrev tile03 : Tile := ⟨{0,2},{1,5},{4,7,10},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 04. -/
abbrev tile04 : Tile := ⟨{0,2},{1,5},{3,4,7},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 05. -/
abbrev tile05 : Tile := ⟨{0,2},{1,4},{7,8,10},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 06. -/
abbrev tile06 : Tile := ⟨{0,2},{1,4},{7,8,10},{2,4,6,10},{0,1,3,7}⟩
/-- Five sets of residues specifying the sector-seven representative 07. -/
abbrev tile07 : Tile := ⟨{0,2},{1,4},{5,7,10},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 08. -/
abbrev tile08 : Tile := ⟨{0,4},{1,2},{5,6,7},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 09. -/
abbrev tile09 : Tile := ⟨{0,1},{2,4},{5,6,7},{0,6,7,9},{1,3,8,10}⟩
/-- Five sets of residues specifying the sector-seven representative 10. -/
abbrev tile10 : Tile := ⟨{0,4},{1,2},{3,5,8},{3,5,6,8},{1,2,9,10}⟩
/-- Five sets of residues specifying the sector-seven representative 11. -/
abbrev tile11 : Tile := ⟨{0,2},{1,4},{3,5,6},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 12. -/
abbrev tile12 : Tile := ⟨{0,2},{1,4},{3,5,6},{2,4,6,10},{0,1,3,7}⟩
/-- Five sets of residues specifying the sector-seven representative 13. -/
abbrev tile13 : Tile := ⟨{0,2},{1,3},{5,6,8},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 14. -/
abbrev tile14 : Tile := ⟨{0,3},{1,2},{4,8,9},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 15. -/
abbrev tile15 : Tile := ⟨{0,3},{1,2},{4,8,9},{0,6,7,9},{1,2,3,5}⟩
/-- Five sets of residues specifying the sector-seven representative 16. -/
abbrev tile16 : Tile := ⟨{0,3},{1,2},{4,8,9},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 17. -/
abbrev tile17 : Tile := ⟨{0,5,6},{1,2,3},{8,10},{3,5,6,8},{1,2,9,10}⟩
/-- Five sets of residues specifying the sector-seven representative 18. -/
abbrev tile18 : Tile := ⟨{0,3,6},{1,2,5},{8,10},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 19. -/
abbrev tile19 : Tile := ⟨{0,2,6},{1,3,5},{8,10},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 20. -/
abbrev tile20 : Tile := ⟨{0,2,6},{1,3,5},{8,10},{2,4,6,10},{0,1,3,7}⟩
/-- Five sets of residues specifying the sector-seven representative 21. -/
abbrev tile21 : Tile := ⟨{0,2,5},{1,3,6},{8,10},{1,4,7,10},{2,3,8,9}⟩
/-- Five sets of residues specifying the sector-seven representative 22. -/
abbrev tile22 : Tile := ⟨{0,1,6},{2,3,5},{8,10},{1,4,7,10},{2,3,8,9}⟩
/-- Five sets of residues specifying the sector-seven representative 23. -/
abbrev tile23 : Tile := ⟨{0,1,5},{2,3,6},{8,10},{3,5,6,8},{2,4,7,9}⟩
/-- Five sets of residues specifying the sector-seven representative 24. -/
abbrev tile24 : Tile := ⟨{0,1,2},{3,5,6},{8,10},{3,5,6,8},{1,3,8,10}⟩
/-- Five sets of residues specifying the sector-seven representative 25. -/
abbrev tile25 : Tile := ⟨{0,5,6},{1,2,3},{4,10},{1,4,7,10},{2,5,6,9}⟩
/-- Five sets of residues specifying the sector-seven representative 26. -/
abbrev tile26 : Tile := ⟨{0,3,5},{1,2,6},{4,10},{3,5,6,8},{2,4,7,9}⟩
/-- Five sets of residues specifying the sector-seven representative 27. -/
abbrev tile27 : Tile := ⟨{0,1,3},{2,5,6},{4,10},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 28. -/
abbrev tile28 : Tile := ⟨{0,1,2},{3,5,6},{4,10},{3,5,6,8},{1,3,8,10}⟩
/-- Five sets of residues specifying the sector-seven representative 29. -/
abbrev tile29 : Tile := ⟨{0,3,7},{1,2,4},{8,9},{0,6,7,9},{1,2,3,5}⟩
/-- Five sets of residues specifying the sector-seven representative 30. -/
abbrev tile30 : Tile := ⟨{0,3,7},{1,2,4},{8,9},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 31. -/
abbrev tile31 : Tile := ⟨{0,3,4},{1,2,7},{8,9},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 32. -/
abbrev tile32 : Tile := ⟨{0,2,3},{1,4,7},{8,9},{3,5,6,8},{1,2,9,10}⟩
/-- Five sets of residues specifying the sector-seven representative 33. -/
abbrev tile33 : Tile := ⟨{0,1,4},{2,3,7},{8,9},{1,4,7,10},{0,5,8,9}⟩
/-- Five sets of residues specifying the sector-seven representative 34. -/
abbrev tile34 : Tile := ⟨{0,1,3},{2,4,7},{8,9},{1,4,7,10},{2,3,8,9}⟩
/-- Five sets of residues specifying the sector-seven representative 35. -/
abbrev tile35 : Tile := ⟨{0,1,2},{3,4,7},{8,9},{3,5,6,8},{1,3,8,10}⟩
/-- Five sets of residues specifying the sector-seven representative 36. -/
abbrev tile36 : Tile := ⟨{0,3,6},{1,2,4},{9,10},{0,6,7,9},{1,2,3,5}⟩
/-- Five sets of residues specifying the sector-seven representative 37. -/
abbrev tile37 : Tile := ⟨{0,3,6},{1,2,4},{9,10},{3,5,6,8},{1,4,7,10}⟩
/-- Five sets of residues specifying the sector-seven representative 38. -/
abbrev tile38 : Tile := ⟨{0,1,6},{2,3,4},{9,10},{1,4,7,10},{3,5,6,8}⟩
/-- Five sets of residues specifying the sector-seven representative 39. -/
abbrev tile39 : Tile := ⟨{0,1,4},{2,3,6},{9,10},{1,4,7,10},{2,3,8,9}⟩
/-- Five sets of residues specifying the sector-seven representative A. -/
abbrev tileA : Tile := ⟨{9,2},{10,1},{0,5,6},{0,5,7,10},{1,2,3,9}⟩
/-- Five sets of residues specifying the sector-seven representative B. -/
abbrev tileB : Tile := ⟨{9,2},{10,1},{0,5,6},{1,2,9,10},{0,3,5,7}⟩

/-- Table of forty-one sector-seven representatives in portrait order. -/
abbrev tile : Fin 41 → Tile :=
  ![tile01,tile02,tile03,tile04,tile05,tile06,tile07,tile08,
    tile09,tile10,tile11,tile12,tile13,tile14,tile15,tile16,
    tile17,tile18,tile19,tile20,tile21,tile22,tile23,tile24,
    tile25,tile26,tile27,tile28,tile29,tile30,tile31,tile32,
    tile33,tile34,tile35,tile36,tile37,tile38,tile39,tileA,
    tileB]

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
