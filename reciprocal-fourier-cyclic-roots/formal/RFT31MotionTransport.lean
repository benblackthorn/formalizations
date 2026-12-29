module

public import RFT31MotionFull
public import RFT31MotionTurn

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

variable {ω : ℂ}

theorem byTracking {F G : Presentation} (hw : IsPrimitiveRoot ω 26)
    (h : atPresentation F ω) (hc : tracked F G) : atPresentation G ω := by
  obtain ⟨p,hp⟩ := hc
  constructor
  · intro t ht
    have hn := Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one t) ht.orderOf_pos.ne'
    obtain ⟨g,hg⟩ := hp t hn
    have hh := h.1 _ (turnTorsion p ht)
    rw [hg]
    exact ⟨movedTorsion g hh.1, fun he =>
      movedFull hw g (hh.2 (fun hm => he ((turnTwelfth p t).mp hm)))⟩
  · obtain ⟨E,hE,hF⟩ := h.2
    refine ⟨turn p ⁻¹' E, hE.preimage (turnInjective p).injOn, ?_⟩
    intro t ht he
    obtain ⟨g,hg⟩ := hp t ht
    rw [hg]
    exact movedFull hw g (hF _ (turnNorm p ht) he)

theorem allTracked {F G : Presentation} (hw : IsPrimitiveRoot ω 26)
    (h : ∀ t, IsOfFinOrder t → fullEnds ω (F t)) (hc : tracked F G) :
    ∀ t, IsOfFinOrder t → fullEnds ω (G t) := by
  obtain ⟨p,hp⟩ := hc
  intro t ht
  have hn := Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one t) ht.orderOf_pos.ne'
  obtain ⟨g,hg⟩ := hp t hn
  rw [hg]
  exact movedFull hw g (h _ (turnTorsion p ht))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
