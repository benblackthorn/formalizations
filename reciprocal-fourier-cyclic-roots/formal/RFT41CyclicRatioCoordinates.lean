module

public import RFT41CyclicLagCritical

public section

/- Independent coordinate presentation. No project owner identification. -/

open scoped BigOperators

namespace CyclicLocalizationFragment.Ratio
noncomputable section

variable {n l : ℕ}

/-- Exactly k cyclic consecutive factors, starting at i. -/
@[expose] def runProd {M : Type*} [CommMonoid M] (w : ZMod n → M)
    (i : ZMod n) (k : ℕ) : M :=
  ∏ j ∈ Finset.range k, w (i + (j : ZMod n))

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

variable [NeZero n]

end
end CyclicLocalizationFragment.Ratio
