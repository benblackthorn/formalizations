module

public import RFT31FurtherOffsets
public import RFT31CircleRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

variable {P : Raw} {t ω ν : ℂ}

theorem pairedLag (hp : samples P) (ht : t ≠ 0) (b : Bool) :
    mating (plain P b t) (plain P (!b) t) := by
  have he := ((six_to_all root26 (narrowAt hp false) (narrowAt hp true)
    (sampleTest hp)).1 t ht).1
  cases b
  · exact he
  · intro h hn
    rw [add_comm]
    exact he h hn

theorem actualPair (hp : samples P) (ht : ‖t‖ = 1) (b : Bool) :
    source P t (!b) ∈ mates (source P t b) := by
  have hx := unitAt hp ht b
  have hy := unitAt hp ht (!b)
  have ht' := normNe ht
  rw [rephased hp ht', rephased hp ht']
  refine ⟨atZero hy,unitZero hx,unitZero hy,?_⟩
  rw [sameLag (normNe (hx 0)),sameLag (normNe (hy 0))]
  exact pairedLag hp ht' b

theorem hasWitness (hp : samples P) (ht : ‖t‖ = 1) (b : Bool) :
    source P t b 0 = 1 := by
  rw [rephased hp (normNe ht)]
  exact atZero (unitAt hp ht b)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
