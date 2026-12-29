module

public import RFT31CircleColors
public import RFT31AmplitudeFrequency
public import RFT31PeelRoot
public import RFT31CubeSmall

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

/-- Exact division of both alternating sums before using the total-two
norm obstruction. No assumption on nonvanishing, orientation or sign. -/
theorem individual_norms {ρ : ℂ} (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (ha : n + 1 = 3 ^ a) (hv : fixedOrder v (period s)) (hx : fixedOrder x (period s))
    (hm : mating v x) :
    mass (ordinary v) = 1 ∧ mass (ordinary x) = 1 ∧
      mass (alternating v) = 3 ^ a ∧ mass (alternating x) = 3 ^ a := by
  obtain ⟨he, hf⟩ := powers ha (fixed_torsion hv) (fixed_torsion hx) hm
  obtain ⟨iv, jv⟩ := integral_pair hρ hv
  obtain ⟨ix, jx⟩ := integral_pair hρ hx
  obtain ⟨mv, mx, _, _⟩ := Diagonal.two s ρ _ _ hρ iv ix he
  obtain ⟨z, w, hz, hw, hvz, hxw, hh⟩ := divide s a ρ _ _ hρ jv jx hf
  obtain ⟨mz, mw, _, _⟩ := Diagonal.two s ρ _ _ hρ hz hw hh
  refine ⟨mv, mx, ?_, ?_⟩
  · rw [hvz, mass_mul, mass_pow, lambda_mass hρ, mz, mul_one]
  · rw [hxw, mass_mul, mass_pow, lambda_mass hρ, mw, mul_one]

theorem signed_anchors (ha : n + 1 = 3 ^ a) (hω : IsPrimitiveRoot ω n)
    (hv : fixedOrder v (period s)) (hx : fixedOrder x (period s)) (hm : mating v x) :
    anchors ω v ∧ anchors ω x := by
  have hρ := Complex.isPrimitiveRoot_exp (3 ^ (s+1)) (pow_ne_zero _ (by decide))
  obtain ⟨mv, mx, dv, dx⟩ := individual_norms hρ ha hv hx hm
  have ht := fixed_torsion hv
  have hu := fixed_torsion hx
  have hn := even_length ha
  exact ⟨⟨(zero_value hω ht).trans mv,
    (middle_value hω hn ht).trans (dv.trans (cast_length ha).symm)⟩,
    ⟨(zero_value hω hu).trans mx,
    (middle_value hω hn hu).trans (dx.trans (cast_length ha).symm)⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
