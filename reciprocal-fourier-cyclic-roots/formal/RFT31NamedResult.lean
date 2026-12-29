module

public import RFT31NamedCounts
public import RFT31NamedRoles
public import RFT31NamedFibres
import RFT31EligibleRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

open NinthFibre CyclicFibre

theorem namedClassification : namedLabels :=
  ⟨⟨actualClassifier, actualClassifier_iff⟩,
    fun k => ⟨ternaryBand k, circleBand k, rigidBand k, primitiveBand k⟩⟩

/-- The named ninth-root classes and the fixed-shore conclusions of Theorem 3.1. -/
theorem finiteNamedNinth : namedNinth :=
  ⟨all_listed_sources, counted, namedClassification, byKey, byEntry⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
