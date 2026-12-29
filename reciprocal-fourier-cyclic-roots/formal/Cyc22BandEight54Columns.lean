module

public import Cyc22BandEight54RowsCover
public import Cyc22BandEight64NoHoleShoreSets
public import Cyc22BandEight64NoHoleRowMount

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Scalar representatives of the ordered pair, not a quotient
by interchanging even and odd. The two four-slot lists may overlap. -/
@[expose] def columnTable : Fin 12 → Fin 8 → Fin 8 → ℕ :=
  ![![![0,1,2,8,0,1,3,7],
      ![0,1,2,8,0,1,4,6],
      ![0,1,2,8,0,2,3,6],
      ![0,1,2,8,0,2,4,5],
      ![0,1,2,8,0,3,9,10],
      ![0,1,2,8,0,4,8,10],
      ![0,1,2,8,0,5,7,10],
      ![0,1,2,8,0,5,8,9]],
    ![![0,1,2,8,0,6,7,9],
      ![0,1,2,8,1,2,3,5],
      ![0,1,2,8,1,2,9,10],
      ![0,1,2,8,1,3,8,10],
      ![0,1,2,8,1,4,7,10],
      ![0,1,2,8,1,4,8,9],
      ![0,1,2,8,1,5,6,10],
      ![0,1,2,8,1,5,7,9]],
    ![![0,1,2,8,1,6,7,8],
      ![0,1,2,8,2,3,7,10],
      ![0,1,2,8,2,3,8,9],
      ![0,1,2,8,2,4,6,10],
      ![0,1,2,8,2,4,7,9],
      ![0,1,2,8,2,5,6,9],
      ![0,1,2,8,2,5,7,8],
      ![0,1,2,8,3,4,5,10]],
    ![![0,1,2,8,3,4,6,9],
      ![0,1,2,8,3,4,7,8],
      ![0,1,2,8,3,5,6,8],
      ![0,1,2,8,4,5,6,7],
      ![0,1,2,8,6,8,9,10],
      ![1,2,3,5,0,1,2,8],
      ![1,2,3,5,0,1,3,7],
      ![1,2,3,5,0,1,4,6]],
    ![![1,2,3,5,0,2,3,6],
      ![1,2,3,5,0,2,4,5],
      ![1,2,3,5,0,3,9,10],
      ![1,2,3,5,0,4,8,10],
      ![1,2,3,5,0,5,7,10],
      ![1,2,3,5,0,5,8,9],
      ![1,2,3,5,0,6,7,9],
      ![1,2,3,5,1,2,9,10]],
    ![![1,2,3,5,1,3,8,10],
      ![1,2,3,5,1,4,7,10],
      ![1,2,3,5,1,4,8,9],
      ![1,2,3,5,1,5,6,10],
      ![1,2,3,5,1,5,7,9],
      ![1,2,3,5,1,6,7,8],
      ![1,2,3,5,2,3,7,10],
      ![1,2,3,5,2,3,8,9]],
    ![![1,2,3,5,2,4,6,10],
      ![1,2,3,5,2,4,7,9],
      ![1,2,3,5,2,5,6,9],
      ![1,2,3,5,2,5,7,8],
      ![1,2,3,5,3,4,5,10],
      ![1,2,3,5,3,4,6,9],
      ![1,2,3,5,3,4,7,8],
      ![1,2,3,5,3,5,6,8]],
    ![![1,2,3,5,4,5,6,7],
      ![1,2,3,5,6,8,9,10],
      ![1,2,9,10,0,1,2,8],
      ![1,2,9,10,0,1,3,7],
      ![1,2,9,10,0,1,4,6],
      ![1,2,9,10,0,2,3,6],
      ![1,2,9,10,0,2,4,5],
      ![1,2,9,10,1,2,3,5]],
    ![![1,2,9,10,1,3,8,10],
      ![1,2,9,10,1,4,7,10],
      ![1,2,9,10,1,4,8,9],
      ![1,2,9,10,1,5,6,10],
      ![1,2,9,10,1,5,7,9],
      ![1,2,9,10,1,6,7,8],
      ![1,2,9,10,2,3,8,9],
      ![1,2,9,10,2,4,7,9]],
    ![![1,2,9,10,2,5,6,9],
      ![1,2,9,10,2,5,7,8],
      ![1,2,9,10,3,4,7,8],
      ![1,2,9,10,3,5,6,8],
      ![1,2,9,10,4,5,6,7],
      ![1,3,8,10,0,1,2,8],
      ![1,3,8,10,0,1,3,7],
      ![1,3,8,10,0,1,4,6]],
    ![![1,3,8,10,0,2,3,6],
      ![1,3,8,10,0,2,4,5],
      ![1,3,8,10,1,2,3,5],
      ![1,3,8,10,1,2,9,10],
      ![1,3,8,10,1,4,7,10],
      ![1,3,8,10,1,4,8,9],
      ![1,3,8,10,1,5,6,10],
      ![1,3,8,10,1,5,7,9]],
    ![![1,3,8,10,1,6,7,8],
      ![1,3,8,10,2,3,8,9],
      ![1,3,8,10,2,4,7,9],
      ![1,3,8,10,2,5,6,9],
      ![1,3,8,10,2,5,7,8],
      ![1,3,8,10,3,4,7,8],
      ![1,3,8,10,3,5,6,8],
      ![1,3,8,10,4,5,6,7]]]

/-- Eight column entries indexed by a chart split into blocks of eight. -/
@[expose] def columns (c : Fin 96) : Fin 8 → ℕ :=
  columnTable ⟨c.val/8,by omega⟩ ⟨c.val%8,by omega⟩

/-- Even column residues in the selected chart. -/
@[expose] def P (c : Fin 96) := evenSet (fun j => (columns c j : F₁₁))

/-- Odd column residues in the selected chart. -/
@[expose] def N (c : Fin 96) := oddSet (fun j => (columns c j : F₁₁))

/-- The scale intervals are checked by the coverage proof. -/
@[expose] def nRows (s : Fin 2) : ℕ := if s = 0 then 5 else 10

/-- Number of scale representatives for a given column chart. -/
@[expose] def nCols (c : Fin 96) : ℕ :=
  if c.val ∈ ({64,65,67,70,71,72,74,75,76} ∪
      {83,84,86,89,90,91,93,94,95} : Finset ℕ)
  then 5 else 10

/-- Short row type paired with a valid scale index. -/
abbrev RowScale := Σ s : Fin 2, Fin (nRows s)
/-- Column type paired with a valid scale index. -/
abbrev ColScale := Σ c : Fin 96, Fin (nCols c)

/-- Positive index shifted by one and cast to the residue field. -/
@[expose] def factor {n : ℕ} (j : Fin n) : F₁₁ := ((j.val+1 : ℕ) : F₁₁)

/-- Dilated short row set centered at zero. -/
@[expose] def shortScaled (u : RowScale) : Finset F₁₁ :=
  mount 0 (factor u.2) (shortSet u.1)

/-- Even and odd column sets dilated by the same scale. -/
@[expose] def columnScaled (u : ColScale) : Finset F₁₁ × Finset F₁₁ :=
  (mount 0 (factor u.2) (P u.1),mount 0 (factor u.2) (N u.1))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
