module

public import BHP3MarginSlots
public import BHP3MarginTransport

public section

/- From the actual centered submodule to the ordered, nongauge
multiplicity pairs. Equal eigenvalues at distinct slots stay distinct. -/
namespace BHP3Rect.Spectrum.Listed

variable {A : Matrix Site Site ℂ} {E : Matrix Site Pack ℂ}
  {D : Matrix Pack Site ℂ} {v : Point → ℂ}

/-- Equal-eigenvalue entry coordinates for the commutant on the zero-margin subspace. -/
noncomputable def outsideEnd (hm : margins * A = margins)
    (hED : E * D = 1) (hDE : D * E = 1)
    (he : A * E = E * Matrix.diagonal (fun i => v (addressOf i)))
    (oneSlot : ∀ a, v a = 1 ↔ a = gauge) (hi : Function.Injective v) :
    endSpace (restrictW A hm) ≃ₗ[ℂ] (OutsidePairs → ℂ) := by
  let e := centerBasis hm hED hDE he (fun i => oneSlot (addressOf i))
  have hdiag (x : OffSlot → ℂ) :
      restrictW A hm (e x) = e (Matrix.toLin' (offTable v) x) :=
    center_action hm hED hDE he (fun i => oneSlot (addressOf i)) x
  exact (carryEnd e hdiag).symm.trans ((linComm (offTable v)).symm.trans (outsideSpace hi))

theorem centered_dimension_of (hm : margins * A = margins)
    (h : Display A (fun i : Pack => v (addressOf i)))
    (oneSlot : ∀ a, v a = 1 ↔ a = gauge) (hi : Function.Injective v) :
    Module.finrank ℂ centered = 81 ∧
      Module.finrank ℂ (endSpace (restrictW A hm)) = 257 := by
  obtain ⟨E,D,hED,hDE,he⟩ := h
  let e := centerBasis hm hED hDE he (fun i => oneSlot (addressOf i))
  let t := outsideEnd hm hED hDE he oneSlot hi
  constructor
  · rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, off_card]
  · rw [t.finrank_eq, Module.finrank_fintype_fun_eq_card, outside_card]

end BHP3Rect.Spectrum.Listed
