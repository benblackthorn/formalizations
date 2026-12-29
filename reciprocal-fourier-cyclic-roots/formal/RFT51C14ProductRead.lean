module

public import RFT51C14ProductPresentation

public section

noncomputable section
namespace CyclicLocalizationFragment.LogChart.ProductFourteen
open DirectWords
open scoped BigOperators

variable {q : ℂ}

private def align {J : Ideal (PolyRaw 14)}
    (e : J=equations (words (letters 14))) :
    (PolyRaw 14 ⧸ J) ≃ₐ[ℂ] Plain 14 := by
  subst J
  exact AlgEquiv.refl

/-- Identification of the displayed length-fourteen algebra with the time-zero chart. -/
def equivalence (hq : IsPrimitiveRoot q 14) :
    (PolyRaw 14 ⧸ displayed) ≃ₐ[ℂ] TimeZero 14 q :=
  (align displayed_eq).trans (directEquiv hq)

end CyclicLocalizationFragment.LogChart.ProductFourteen
