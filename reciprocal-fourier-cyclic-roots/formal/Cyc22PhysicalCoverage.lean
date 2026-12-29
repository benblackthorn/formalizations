module

public import Cyc22SupportDense
import Cyc22DigitsLabelCentralFlatQuadSevenActualMass

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
namespace C22Incidence.SupportReadback

open Cyc22.LengthInterface (G roster Coverage)

/-- The exact address, not just equality of two reported counts. -/
theorem roster_address (q : C22ProjectiveRoot) (p : Finset G × Finset G) :
    p ∈ roster q.val ↔ address p ∈ c22ActualCanonicalDenseBalancedLabels q := by
  rcases p with ⟨A,V⟩
  rw [address_apply]
  have m : (A,V) ∈ roster q.val ↔ Cyc22.LengthInterface.Live q.val A V := by
    simp [roster]
  exact m.trans ⟨dense_of_live q A V,live_of_dense q A V⟩

theorem roster_card (q : C22ProjectiveRoot) :
    (roster q.val).card = (c22ActualCanonicalDenseBalancedLabels q).card :=
  Finset.card_equiv address (roster_address q)

/-- The live count uses the dense mass alone. No projective Euler value,
transversality, conservation or quotient formula is a premise. -/
theorem coverage (q : C22ProjectiveRoot) : Coverage q.val := by
  unfold Coverage
  rw [roster_card]
  exact CentralFold.QuadJets.Seven.Sixth.physical_mass q

end C22Incidence.SupportReadback
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
