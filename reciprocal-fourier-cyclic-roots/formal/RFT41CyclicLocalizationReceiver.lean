module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- Criterion for the two ordered generator identities over a genuine localization. All quotients
are by generated ideals, not radicals. -/

open scoped BigOperators

namespace CyclicLocalizationFragment

variable {I J C R S : Type*} [CommRing R] [CommRing S]

/-- Ideal spanned by the indexed polynomial equations. -/
@[expose] noncomputable def equations (p : I → R) : Ideal R := Ideal.span (Set.range p)

variable [Fintype I] [Fintype J]
variable (K : Type*) [CommRing K] [Algebra K R] [Algebra K S]
  [Algebra R S] [IsScalarTower K R S]

end CyclicLocalizationFragment
