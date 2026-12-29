module

public import RFT31FurtherTorsion
public import RFT31FurtherFull
public import RFT31MotionResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

variable {P : Raw} {t ω ν : ℂ}

/-- No arithmetic assumption is used at t^12 = 1 for the torsion conclusion. -/
theorem direct (hp : samples P) (hw : IsPrimitiveRoot ω 26)
    (hc : guards P) : atPresentation (source P) ω :=
  ⟨fun _t ht => ⟨everyTorsion hp ht,outsideTwelve hp hw hc ht⟩, genericFull hp hw hc⟩

/-- Any further signed presentation, with the two admissible source routes. -/
theorem furtherPresentation : transfer := by
  intro Q u z hu hz h
  rcases h with ⟨hp,hq|⟨i,hi⟩⟩
  · exact direct hp hz hq
  · exact ((authorizedImages i u z hu hz).2 _ hi).1

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
