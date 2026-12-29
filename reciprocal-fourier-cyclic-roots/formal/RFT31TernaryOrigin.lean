module

public import RFT31AmplitudeFrequency
public import RFT31AmplitudeIntegral
public import RFT31CubeSmall

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower

variable {n : ℕ} [NeZero n] {ω : ℂ} {A B x : ZMod n → ℂ}

open Amplitude

/-- The total 2 at zero is split *before* constructing a graph. -/
theorem zero_mass {s : ℕ} (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A (3 ^ (s+1))) (hb : fixedOrder B (3 ^ (s+1))) (hm : mating A B) :
    profile ω A 0 = 1 ∧ profile ω B 0 = 1 := by
  let ρ := Complex.exp (2 * Real.pi * Complex.I / (3 ^ (s+1) : ℕ))
  have hu : IsPrimitiveRoot ρ (3 ^ (s+1)) :=
    Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ (by decide))
  have ht := fixed_torsion ha
  have hv := fixed_torsion hb
  have he : mass (ordinary A) + mass (ordinary B) = 2 := by
    rw [← zero_value hω ht, ← zero_value hω hv, opposite_profile hω hv ht hm,
      opposite, pooled, ite_eq_left rfl]
    ring
  obtain ⟨h1,h2,_⟩ := Diagonal.two s ρ _ _ hu (ordinary_mem hu ha) (ordinary_mem hu hb) he
  rw [zero_value hω ht, zero_value hω hv]
  exact ⟨h1,h2⟩

theorem zero_value_ternary (hω : IsPrimitiveRoot ω n) (ha : fixedOrder A 3)
    (hb : fixedOrder B 3) (hm : mating A B) : profile ω B 0 = 1 :=
  (zero_mass (s := 0) hω ha hb hm).2

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
