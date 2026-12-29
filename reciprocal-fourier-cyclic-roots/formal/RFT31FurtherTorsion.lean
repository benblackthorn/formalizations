module

public import RFT31FurtherPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

variable {P : Raw} {t ω ν : ℂ}

theorem signedOrder (hp : samples P) (ht : IsOfFinOrder t) (b : Bool) (j : Time) :
    IsOfFinOrder (source P t b j) := by
  have hf := fixed_torsion (phase_lcm (narrowAt hp b) ht.orderOf_pos (pow_orderOf_eq_one t))
  rw [rephased hp (normNe (torsionNorm ht))]
  exact quotient_order (hf j) (hf 0)

theorem everyTorsion (hp : samples P) (ht : IsOfFinOrder t) :
    torsionEnds (source P t) := by
  intro b
  have hn := torsionNorm ht
  refine ⟨hasWitness hp hn b,signedOrder hp ht b,
    ⟨actualPair hp hn b,signedOrder hp ht (!b)⟩,?_⟩
  rw [rephased hp (normNe hn), sameTorsion (unitAt hp hn b)]
  have he := torsion_circle _ _ (narrowAt hp false) (narrowAt hp true) (sampleTest hp) t ht
  cases b
  · exact he.1
  · exact he.2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
