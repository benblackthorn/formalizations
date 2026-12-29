module

public import RFT31EdgeGauge
public import RFT31EdgeRectangular

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {x u : I → ℂ}

theorem affine_compact (hd : dual A B) (hw : avoids (Fintype.card I) w) (o : I) :
    IsCompact (Rect.points (equations A B w o) ℂ) := by
  rw [← image_gauge]
  exact (spherical_compact hd hw).image_of_continuousOn (gauge_continuous A B w o)

/-- Subset exclusion implies finiteness of the full dephased reciprocal
scheme and of its ordinary complex support, without positivity hypotheses. -/
theorem finite_fibre (hd : dual A B) (hw : avoids (Fintype.card I) w) (o : I) :
    finiteFibre A B w o := by
  obtain ⟨hm, hf⟩ := Rect.finite_of_compact _ (affine_compact hd hw o)
  refine ⟨hm, ?_⟩
  apply (hf.image (fun p : I ⊕ I → ℂ => fun i => p (.inl i))).subset
  exact fun x hx => ⟨paired x, paired_mem hx, rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
