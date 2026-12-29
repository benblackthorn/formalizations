module

public import RFT31MotionStatement
public import RFT31NormalizeStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open ThreePower.Circle.Finite29.Dephase

/-- Presentation of the two strands of a chosen family with fixed first parameter. -/
noncomputable abbrev started (i : Fin 29) (u : ℂ) : Presentation :=
  fun t b => strand i b u t

/-- The two actual normalized mates survive every named comparison;
only the opposite-phase case adds all torsion parameters to the
full-fibre conclusion. Nothing identifies a missing source by count. -/
@[expose] def startsTracked : Prop :=
  ∀ (i : Fin 29) (u ω : ℂ), IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
    atPresentation (started i u) ω ∧
    (∀ G, tracked (started i u) G →
      atPresentation G ω ∧ (i = 16 → ∀ t, IsOfFinOrder t → fullEnds ω (G t)))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
