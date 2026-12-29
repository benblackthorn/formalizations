module

public import Cyc22DigitsLabelCentralFlatJetPlaque
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic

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

/-- Positions label sites; the repeated value at 7 and 8 is intentional. -/
@[expose] def swatch : Bool → Fin 11 → Vec ℤ
  | true => ![![0,1,-1],![-1,0,1],![1,-1,0],![-1,1,-1],![-1,-1,1],
      ![-1,-1,-1],![1,-1,-1],![1,1,-1],![1,1,1],![-1,1,1],![1,-1,1]]
  | false => ![![0,1,1],![-1,0,-1],![1,-1,1],![-1,1,0],![-1,-1,-1],
      ![-1,-1,1],![1,-1,-1],![1,1,-1],![1,1,-1],![-1,1,1],![1,-1,1]]

/-- Field-indexed trace read from the chosen sign table. -/
abbrev sketch (e : Bool) : Trace := fun x => swatch e ⟨x.val,ZMod.val_lt x⟩

theorem sketch_cell (e : Bool) (r : F) (i : Fin 3) :
    sketch e r i = intTone (frame e i-r) := by
  have hl := ZMod.val_lt r
  rw [← ZMod.natCast_zmod_val r]
  generalize r.val = n at hl ⊢
  cases e <;> fin_cases i <;> interval_cases n <;> decide

theorem sketch_honest (e : Bool) : Honest (frame e) (sketch e) := by
  intro r
  funext i
  rw [embed3,sketch_cell,intTone_cast]

/-- Number of column records for the selected frame orientation. -/
abbrev nC (e : Bool) := if e then 6 else 3
/-- Number of row records for the selected frame orientation. -/
abbrev nR (e : Bool) := if e then 3 else 15

/-- After each key set come C anchors, support losses, and binomial
weights; all are checked from the ordered character curve. -/
@[expose] def cData : (e : Bool) → Fin (nC e) → Plaque
  | true =>
    ![⟨{0,5,8},0,0,1⟩,
      ⟨{1,5,8},1,0,1⟩,
      ⟨{2,5,8},2,0,1⟩,
      ⟨{3,5,8,10},3,2,4⟩,
      ⟨{4,5,7,8},4,2,4⟩,
      ⟨{5,6,8,9},6,2,4⟩]
  | false =>
    ![⟨{0,4,6,9},0,2,4⟩,
      ⟨{1,2,4,10},1,2,4⟩,
      ⟨{4,5,7,8},5,2,4⟩]

/-- For R, the last two fields are a second site and a bit
marking intersection with the C condition. -/
@[expose] def rData : (e : Bool) → Fin (nR e) → LinePlaque
  | true =>
    ![⟨⟨{0,3,7},0,1,1⟩,3,false⟩,
      ⟨⟨{1,4,9},1,1,1⟩,4,false⟩,
      ⟨⟨{2,6,10},2,1,1⟩,6,false⟩]
  | false =>
    ![⟨⟨{0,2,10},0,0,1⟩,2,false⟩,
      ⟨⟨{1,2,10},1,0,1⟩,2,true⟩,
      ⟨⟨{2,3,10},2,0,1⟩,3,false⟩,
      ⟨⟨{2,4,10},2,0,1⟩,4,true⟩,
      ⟨⟨{2,5,10},2,1,1⟩,5,false⟩,
      ⟨⟨{2,6,10},2,1,1⟩,6,false⟩,
      ⟨⟨{0,7,8},0,0,1⟩,7,false⟩,
      ⟨⟨{1,7,8},1,0,1⟩,7,false⟩,
      ⟨⟨{2,7,8,10},2,1,4⟩,7,false⟩,
      ⟨⟨{3,7,8},3,0,1⟩,7,false⟩,
      ⟨⟨{4,7,8},4,0,1⟩,7,true⟩,
      ⟨⟨{5,7,8},5,0,1⟩,7,true⟩,
      ⟨⟨{6,7,8},6,1,1⟩,7,false⟩,
      ⟨⟨{2,9,10},2,0,1⟩,9,false⟩,
      ⟨⟨{7,8,9},7,0,1⟩,9,false⟩]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
