module

public import RFT31BoundedPhysical
public import RFT31BoundedConstructible

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Reading

open PrimeSpectrum

/-- One bounded polynomial, no assumption of a bounded affine locus. -/
theorem finiteValues : boundedImage := by
  intro J H _ _ F p R h
  rw [exactImage]
  apply finitePhysical (constructible p F) R
  intro z hz
  rw [← exactImage] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact h x hx

end Legendre.Kary.Signed.Laurent.FourierNewton.Reading
