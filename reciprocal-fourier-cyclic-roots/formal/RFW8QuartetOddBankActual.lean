module

public import RFCentralUniversalFourierFour
import RFCentralQuartetAffineFixed
import RFW8QuartetOddBank

public section

namespace RF.Central11.CoefficientSaturation

/-- An actual ordered four-by-four prime Fourier minor has a signed unit
integer cyclic coefficient, by the four exhaustive affine types. -/
theorem w8_quartet_bank_signed_unit {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (a b : Fin 4 → ZMod 11) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ j, minorBank a b j = 1 ∨ minorBank a b j = -1 := by
  obtain ⟨t,m,c,σ,hm,ar⟩ := quartet_affine_fixed a ha
  obtain ⟨u,n,d,τ,hn,br⟩ := quartet_affine_fixed b hb
  have ae : a = fun i => m * fixedLabel t (σ i) + c := funext ar
  have be : b = fun i => n * fixedLabel u (τ i) + d := funext br
  rw [ae,be]
  exact w8_affine_quartet_bank_signed_unit hq t u m n c d hm hn σ τ

end RF.Central11.CoefficientSaturation
