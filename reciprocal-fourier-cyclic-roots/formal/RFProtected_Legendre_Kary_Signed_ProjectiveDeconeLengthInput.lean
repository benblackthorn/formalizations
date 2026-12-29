module

public import RFProtected_Legendre_Kary_Signed_ProjectiveDeconeData
public import Mathlib.Data.Finset.Powerset

/-! A transparent named literature input on the actual localized decone.
There is no axiom or paper-specific numerical value in this declaration. -/

public section
noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Laurent.FourierNewton

namespace ProjectiveDeconeData

variable {A : Type*} {I : Type*} [Fintype A] [Fintype I] (D : ProjectiveDeconeData A I)

/-- Projective inclusion-exclusion before the outer beta sign. Rank is
central, and the factor at infinity remains a label. -/
@[expose] def projectiveRankEuler : ℤ :=
  ∑ E ∈ (Finset.univ : Finset I).powerset,
    (-1 : ℤ) ^ E.card * ((Fintype.card A : ℤ) - (D.centralRank E : ℤ))

end ProjectiveDeconeData

universe u v

end Legendre.Kary.Signed.Laurent.FourierNewton
