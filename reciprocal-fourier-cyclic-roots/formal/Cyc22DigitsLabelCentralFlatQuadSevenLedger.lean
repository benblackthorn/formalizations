module

public import Cyc22DigitsLabelCentralFlatQuadSevenPainted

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

namespace Sixth

@[expose] section

/-- Split of the fixed nodes into doubles and holes. The three
numbers are proposed upper budgets for Q=1, Q=2 at zero mean
difference, and for nonzero difference. Each needs its proof. -/
structure Entry where
  /-- Residues added to the common set for the second column block. -/
  r : Keys
  /-- Residues added to the common set for the first column block. -/
  h : Keys
  /-- Stationary contribution at quadratic parameter one. -/
  one : ℕ
  /-- Stationary contribution at quadratic parameter two. -/
  two : ℕ
  /-- Contribution of displaced configurations. -/
  shifted : ℕ
  deriving DecidableEq

end

/-- Sheet formed by adjoining the common negative set to both parts. -/
abbrev Entry.toSheet (e : Entry) (i : Fin 15) : Sheet :=
  ⟨e.h ∪ (paint i).n,e.r ∪ (paint i).n⟩

/-- Sum of the two stationary counts and the displaced count. -/
abbrev Entry.cost (e : Entry) := e.one + e.two + e.shifted

/-- List of residue-set pairs and three cost counts for panel 0. -/
abbrev bill0 : Finset Entry :=
  {⟨{2,3},{5,9},0,0,0⟩,
   ⟨{2,5},{3,9},0,1,0⟩,
   ⟨{2,9},{3,5},0,1,0⟩}

/-- List of residue-set pairs and three cost counts for panel 1. -/
abbrev bill1 : Finset Entry :=
  {⟨{2,4},{5,6},2,0,0⟩,
   ⟨{2,5},{4,6},0,0,0⟩,
   ⟨{2,6},{4,5},0,1,0⟩}

/-- List of residue-set pairs and three cost counts for panel 2. -/
abbrev bill2 : Finset Entry :=
  {⟨{4,5},{6,7},0,0,0⟩,
   ⟨{4,6},{5,7},0,0,0⟩,
   ⟨{4,7},{5,6},3,1,0⟩}

/-- List of residue-set pairs and three cost counts for panel 3. -/
abbrev bill3 : Finset Entry :=
  {⟨{3,5},{7,10},0,1,0⟩,
   ⟨{3,7},{5,10},0,0,0⟩,
   ⟨{3,10},{5,7},0,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 4. -/
abbrev bill4 : Finset Entry :=
  {⟨{0,3},{7,9},0,0,0⟩,
   ⟨{0,7},{3,9},0,1,0⟩,
   ⟨{0,9},{3,7},0,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 5. -/
abbrev bill5 : Finset Entry :=
  {⟨{0,5},{6,7},0,0,0⟩,
   ⟨{0,6},{5,7},0,0,0⟩,
   ⟨{0,7},{5,6},2,1,0⟩}

/-- List of residue-set pairs and three cost counts for panel 6. -/
abbrev bill6 : Finset Entry :=
  {⟨{0,4},{5,6},2,1,0⟩,
   ⟨{0,5},{4,6},0,0,0⟩,
   ⟨{0,6},{4,5},0,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 7. -/
abbrev bill7 : Finset Entry :=
  {⟨{0,4},{6,7},0,0,0⟩,
   ⟨{0,6},{4,7},0,1,0⟩,
   ⟨{0,7},{4,6},0,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 8. -/
abbrev bill8 : Finset Entry :=
  {⟨{4,5},{9,10},1,0,0⟩,
   ⟨{4,9},{5,10},0,0,0⟩,
   ⟨{4,10},{5,9},0,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 9. -/
abbrev bill9 : Finset Entry :=
  {⟨{0,4},{5,7},0,0,0⟩,
   ⟨{0,5},{4,7},0,1,0⟩,
   ⟨{0,7},{4,5},0,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 10. -/
abbrev bill10 : Finset Entry :=
  {⟨{0,3,4},{5,7,9},0,0,0⟩,
   ⟨{0,3,5},{4,7,9},1,0,0⟩,
   ⟨{0,3,7},{4,5,9},0,0,0⟩,
   ⟨{0,3,9},{4,5,7},0,0,0⟩,
   ⟨{0,4,5},{3,7,9},0,0,0⟩,
   ⟨{0,4,7},{3,5,9},0,0,0⟩,
   ⟨{0,4,9},{3,5,7},0,0,0⟩,
   ⟨{0,5,7},{3,4,9},1,2,0⟩,
   ⟨{0,5,9},{3,4,7},0,0,0⟩,
   ⟨{0,7,9},{3,4,5},0,1,0⟩}

/-- List of residue-set pairs and three cost counts for panel 11. -/
abbrev bill11 : Finset Entry :=
  {⟨{0,2,3},{4,6,9},2,0,0⟩,
   ⟨{0,2,4},{3,6,9},0,0,0⟩,
   ⟨{0,2,6},{3,4,9},0,1,0⟩,
   ⟨{0,2,9},{3,4,6},0,0,0⟩,
   ⟨{0,3,4},{2,6,9},0,0,0⟩,
   ⟨{0,3,6},{2,4,9},2,1,0⟩,
   ⟨{0,3,9},{2,4,6},1,0,0⟩,
   ⟨{0,4,6},{2,3,9},1,0,0⟩,
   ⟨{0,4,9},{2,3,6},0,0,0⟩,
   ⟨{0,6,9},{2,3,4},1,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 12. -/
abbrev bill12 : Finset Entry :=
  {⟨{2,3,5},{6,7,9},0,0,0⟩,
   ⟨{2,3,6},{5,7,9},0,0,0⟩,
   ⟨{2,3,7},{5,6,9},0,1,0⟩,
   ⟨{2,3,9},{5,6,7},0,0,0⟩,
   ⟨{2,5,6},{3,7,9},0,0,0⟩,
   ⟨{2,5,7},{3,6,9},0,0,0⟩,
   ⟨{2,5,9},{3,6,7},0,1,0⟩,
   ⟨{2,6,7},{3,5,9},0,0,0⟩,
   ⟨{2,6,9},{3,5,7},1,0,0⟩,
   ⟨{2,7,9},{3,5,6},0,1,0⟩}

/-- List of residue-set pairs and three cost counts for panel 13. -/
abbrev bill13 : Finset Entry :=
  {⟨{3,4,6},{7,8,9},1,0,0⟩,
   ⟨{3,4,7},{6,8,9},0,0,0⟩,
   ⟨{3,4,8},{6,7,9},0,0,0⟩,
   ⟨{3,4,9},{6,7,8},0,1,0⟩,
   ⟨{3,6,7},{4,8,9},0,1,0⟩,
   ⟨{3,6,8},{4,7,9},1,0,0⟩,
   ⟨{3,6,9},{4,7,8},0,1,0⟩,
   ⟨{3,7,8},{4,6,9},0,0,0⟩,
   ⟨{3,7,9},{4,6,8},1,2,0⟩,
   ⟨{3,8,9},{4,6,7},1,0,0⟩}

/-- List of residue-set pairs and three cost counts for panel 14. -/
abbrev bill14 : Finset Entry :=
  {⟨{2,9},{1,10},0,0,2⟩,
   ⟨{9,1},{2,10},0,0,0⟩,
   ⟨{9,10},{1,2},0,0,0⟩}

/-- Indexed family of all fifteen lists of candidate entries. -/
abbrev bills : Fin 15 → Finset Entry :=
  ![bill0,bill1,bill2,bill3,bill4,bill5,bill6,bill7,
    bill8,bill9,bill10,bill11,bill12,bill13,bill14]

/-- Sheets obtained by interpreting each entry relative to its panel index. -/
abbrev localSheets (i : Fin 15) := (bills i).image (fun e => e.toSheet i)

/-- Union of the sheets arising from the fifteen panels. -/
abbrev sheets := Finset.univ.biUnion localSheets

/-- Arithmetic over the proposed costs alone. -/
theorem cost_only : (∑ i : Fin 15, ∑ e ∈ bills i, e.cost) = 49 := by decide +kernel

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
