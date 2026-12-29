module

public import Cyc22DigitsLabelCentralFlatJetDuoAnchor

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Four ordered axial words. The two exchanged tags
have also been recentered by the row involution x ↦ 1−x. -/
@[expose] def axial (w : Fin 4) : DuoPlate :=
  match w.val with
  | 0 => ⟨![6,1,4],![10,8,7],9,2,10,1,shiftNeg⟩
  | 1 => ⟨![0,5,6],![8,4,2],9,2,10,1,shiftNeg⟩
  | 2 => ⟨![2,4,5],![6,0,8],10,1,9,2,shiftNeg⟩
  | _ => ⟨![4,8,10],![1,7,6],10,1,9,2,shiftNeg⟩

/-- Three ordered oblique words. The exchanged C tag
uses the same row involution and negates the column keys. -/
@[expose] def oblique (w : Fin 3) : DuoPlate :=
  match w.val with
  | 0 => ⟨![2,4,5],![6,0,8],9,1,10,2,shiftNeg⟩
  | 1 => ⟨![6,1,4],![10,8,7],9,1,10,2,shiftNeg⟩
  | _ => ⟨![8,5,9],![4,7,3],9,10,1,2,shiftNeg⟩

/-- Explicit overlapping configuration with the negative offset set. -/
abbrev overlap : DuoPlate := ⟨![5,10,7],![10,8,7],9,2,10,1,shiftNeg⟩
/-- Mirrored overlap with row labels reflected about one half. -/
abbrev reflectedOverlap := overlap.mirror.travel 1 (-1) 0 1

/-- Second and third centered moment data of both row triples. -/
abbrev RowLabel (X : DuoPlate) (x z U V : F) :=
  sqr X.y = x ∧ sqr X.t = z ∧ cub X.y = U ∧ cub X.t = V

/-- Opposite mark sums together with the prescribed square sums. -/
abbrev ColLabel (X : DuoPlate) (r a d : F) :=
  X.topSum = -r ∧ X.gapSum = r ∧ X.topTwo = a ∧ X.gapTwo = d ∧ X.N = shiftNeg

/-- Joint mean, row moment and column moment labels. -/
abbrev TagData (X : DuoPlate) (x z U V r a d : F) :=
  X.UnitMeans ∧ RowLabel X x z U V ∧ ColLabel X r a d

theorem tag_axial :
    TagData (axial 0) 9 1 (-5) 1 0 8 2 ∧
    TagData (axial 1) 6 4 0 8 0 8 2 ∧
    TagData (axial 2) 1 9 (-1) 5 0 2 8 ∧
    TagData (axial 3) 4 6 (-8) 0 0 2 8 := by decide

theorem tag_oblique :
    TagData (oblique 0) 1 9 (-1) 5 1 5 5 ∧
    TagData (oblique 1) 9 1 (-5) 1 1 5 5 ∧
    TagData (oblique 2) 5 5 2 (-2) 3 5 5 := by decide

theorem tag_overlap :
    TagData overlap 9 1 5 1 0 8 2 ∧
    TagData reflectedOverlap 1 9 (-1) (-5) 0 2 8 := by decide

theorem axial_columns (w : Fin 4) :
    (axial w).UnitMeans ∧ (axial w).ZeroWord ∧
    (axial w).N = shiftNeg ∧ (axial w).topSum = (axial w).gapSum := by
  fin_cases w <;> decide

theorem oblique_columns (w : Fin 3) :
    (oblique w).UnitMeans ∧ (oblique w).ZeroWord ∧
    (oblique w).N = shiftNeg ∧ (oblique w).topSum ≠ (oblique w).gapSum ∧
    (oblique w).topSum ≠ 0 := by
  fin_cases w <;> decide

theorem axial_reads (w z : Fin 4) :
    sqr (axial w).y = sqr (axial z).y → w = z := by
  fin_cases w <;> fin_cases z <;> decide

theorem oblique_reads (w z : Fin 3) :
    sqr (oblique w).y = sqr (oblique z).y → w = z := by
  fin_cases w <;> fin_cases z <;> decide

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
