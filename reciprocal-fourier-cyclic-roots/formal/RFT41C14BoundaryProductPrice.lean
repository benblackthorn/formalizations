module

public import RFT41C14BoundaryReadback
public import RFT41C14SixRankJoin

public section

/- Same positive Fourier entry, same original time subset A,
   same ordered rows B and columns Aᶜ. No scheme-holder rewrite. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
open RF.T41.Fourteen.PhysicalLength.Chirp
open CyclicLocalizationFragment
open CyclicLocalizationFragment.LogChart
open RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
open scoped Classical

theorem sum_as_labelled (q : ℂ) :
    sum14 q = RF.T41.Fourteen.Rows.labelled q :=
  literal_getter q (RF.T41.Cyclic.physical (n:=14) q)
    (fun _ _ _ _ => rfl)

theorem product_length {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    Module.Finite ℂ (PolyRaw 14 ⧸ ProductFourteen.displayed) ∧
    Module.finrank ℂ (PolyRaw 14 ⧸ ProductFourteen.displayed) = 8464344 := by
  obtain ⟨fin,dim⟩ := product_degree hq
  rw [sum_as_labelled q,
    RF.T41.Fourteen.Rows.SixTally.labelled_fourteen (q:=q) hq,neg_neg] at dim
  exact ⟨fin,congrArg Int.toNat dim⟩

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
