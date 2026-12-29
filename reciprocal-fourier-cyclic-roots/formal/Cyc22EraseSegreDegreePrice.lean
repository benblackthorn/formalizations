module

public import Cyc22EraseSegreDegreeEquiv
public import Cyc22EraseSegreDegreePriceInterface

public section

/- Positive unnormalized Fourier rows and all 44 labelled cuts.
   The balanced sign is the simultaneous negative of the chart weight. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Cyc22.LengthInterface.Nonresonant
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

theorem pencil_degree (q : ℂ) (live : ev t barrier ≠ 0) :
    Module.Finite ℂ (Critical q (pencil t)) ∧
    (Module.finrank ℂ (Critical q (pencil t)) : ℤ) = -labelledEuler q := by
  obtain ⟨e⟩ := graph_equivalence q live
  obtain ⟨fin,pay⟩ := Nonresonant.Marks.degree_of_pairs q (admitted live)
  let : Module.Finite ℂ (atlas q (weights t)) := fin
  refine ⟨Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective,?_⟩
  rw [← e.toLinearEquiv.finrank_eq,← original_sum]
  exact pay

/-- The whole compact special plane, before subtracting boundary factors. -/
theorem gross_euler (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    Module.Finite ℂ ((finalPlane q a).Special q) ∧
    (Module.finrank ℂ ((finalPlane q a).Special q) : ℤ) = -labelledEuler q := by
  obtain ⟨t,_,live,_,_,eq⟩ := witness hq rad k₀ ok
  refine ⟨(final_data hq rad k₀ ok).2.2.2,?_⟩
  rw [← eq]
  exact (pencil_degree q live).2

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
