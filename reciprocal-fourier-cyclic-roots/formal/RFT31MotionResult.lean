module

public import RFT31MotionScope
public import RFT31MotionTransport
import RFT31NormalizeResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open ThreePower.Circle.Finite29.Dephase

theorem startedTorsion {i : Fin 29} {u t : ℂ} (h : ∀ b, atTorsion i b u t) :
    torsionEnds (started i u t) := by
  intro b
  obtain ⟨h0,hf,hm,_,hs⟩ := h b
  exact ⟨h0,hf,hm,hs⟩

theorem startedFull {i : Fin 29} {u ω t : ℂ} (h : ∀ b, atFull i b u ω t) :
    fullEnds ω (started i u t) := by
  intro b
  obtain ⟨h0,hm,_,hf,he,hs⟩ := h b
  exact ⟨h0,hm,hf,he,hs⟩

theorem actualStart (i : Fin 29) {u ω : ℂ} (hu : IsPrimitiveRoot u 3)
    (hw : IsPrimitiveRoot ω 26) : atPresentation (started i u) ω := by
  obtain ⟨hc,E,hE,hg⟩ := normalized29.2 i u ω hu hw
  constructor
  · intro t ht
    exact ⟨startedTorsion (fun b => (hc b t ht).1),
      fun h => startedFull (fun b => (hc b t ht).2 (.inl h))⟩
  · exact ⟨E,hE,fun t ht hn => startedFull (hg t ht hn)⟩

theorem actualOpposite {u ω : ℂ} (hu : IsPrimitiveRoot u 3)
    (hw : IsPrimitiveRoot ω 26) :
    ∀ t, IsOfFinOrder t → fullEnds ω (started 16 u t) := by
  intro t ht
  exact startedFull (fun b => ((normalized29.2 16 u ω hu hw).1 b t ht).2 (.inr rfl))

theorem authorizedImages : startsTracked := by
  intro i u ω hu hw
  have h := actualStart i hu hw
  refine ⟨h,?_⟩
  intro G hG
  refine ⟨byTracking hw h hG, ?_⟩
  intro e
  subst i
  exact allTracked hw (actualOpposite hu hw) hG

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
