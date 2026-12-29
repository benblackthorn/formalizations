module

public import RFT31FurtherPair
public import RFT31FurtherFibre
public import RFT31OrientResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

variable {P : Raw} {t ω ν : ℂ}

theorem everyFull (hp : samples P) (hw : IsPrimitiveRoot ω 26)
    (ht : ‖t‖ = 1)
    (hc : ∀ b, BoundaryFibre.avoids 26 (CongruenceTorus.profile (point 26) (plain P b t))) :
    fullEnds ω (source P t) := by
  intro b
  have hm := actualPair hp ht b
  have hf := oneGuard hp hw ht (!b) (hc (!b))
  have he := mate_iff (w := weights ω (source P t (!b))) hw hm (fun _ => rfl)
  exact ⟨hasWitness hp ht b,hm,hf,he,finite_mates hf he⟩

theorem byGuards (hp : samples P) (hc : guards P) (b : Bool) :
    safe (chart P b) (point 26) :=
  (groupedWindow _ _ (narrowAt hp b) root26).mp (hc b)

theorem outsideTwelve (hp : samples P) (hw : IsPrimitiveRoot ω 26)
    (hc : guards P) (ht : IsOfFinOrder t) (he : t^12 ≠ 1) :
    fullEnds ω (source P t) :=
  everyFull hp hw (torsionNorm ht) (fun b => (byGuards hp hc b).1 t ht he)

theorem genericFull (hp : samples P) (hw : IsPrimitiveRoot ω 26) (hc : guards P) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ t : ℂ, ‖t‖ = 1 → t ∉ E → fullEnds ω (source P t) := by
  obtain ⟨E,hE,he⟩ := (byGuards hp hc false).2
  obtain ⟨F,hF,hf⟩ := (byGuards hp hc true).2
  refine ⟨E ∪ F,hE.union hF,?_⟩
  intro z hz hn
  apply everyFull hp hw hz
  intro b
  cases b
  · exact he z (normNe hz) (fun h => hn (.inl h))
  · exact hf z (normNe hz) (fun h => hn (.inr h))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
