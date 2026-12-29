module

import Cyc22DigitsLabelCentralFlatEleventh
public import Cyc22PaleyBandSevenSingleGauss

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming wave_order → tone_one

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Quadratic constraint with linear coefficient one and constant three. -/
abbrev Quadratic (a : ℂ) : Prop := a^2 + a + 3 = 0

/-- Quintic relation imposed on the candidate root. -/
abbrev Annihilates (a z : ℂ) : Prop :=
  z^5 = a*z^4 + z^3 - z^2 + (1+a)*z + 1

theorem gauss_laws (q : C22ProjectiveRoot) {K : Keys}
    (h : Half K) {k : F} (hk : k ∈ K) :
    Quadratic (gauss q K) ∧ Annihilates (gauss q K) (capWave q k) := by
  have h₁ := tone_one q k
  have h₀ := tone_sum q (show k ≠ 0 from fun e => half_nonzero h (e ▸ hk))
  unfold elevenSum at h₀
  rw [gauss_at q h hk]
  let z := capWave q k
  change Quadratic (sparse z) ∧ Annihilates (sparse z) z
  change z^11 = 1 at h₁
  change 1+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10 = 0 at h₀
  constructor
  · unfold Quadratic sparse
    linear_combination 3*h₀ + (z^7+2*z^3+2*z^2+2*z)*h₁
  · unfold Annihilates sparse
    linear_combination -h₀ - z^2*h₁

/-- Both signs of the Gauss period work: no conjugation choice
can change which of the two integer coordinates vanish. -/
theorem split_coeff {a : ℂ} (h : Quadratic a) (u v : ℤ) :
    (u : ℂ) + (v : ℂ)*a = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro hz
    unfold Quadratic at h
    have he : (2*(u : ℂ)-(v : ℂ))^2 + 11*(v : ℂ)^2 = 0 := by
      linear_combination 4*((u : ℂ)-(v : ℂ)*a-(v : ℂ))*hz + 4*(v : ℂ)^2*h
    have hi : (2*u-v)^2 + 11*v^2 = 0 := by exact_mod_cast he
    have hv : v^2 = 0 := by nlinarith [sq_nonneg (2*u-v),sq_nonneg v]
    rw [pow_two] at hv
    have hv' : v = 0 := (mul_eq_zero.mp hv).elim id id
    rw [hv',Int.cast_zero,zero_mul,add_zero] at hz
    exact ⟨by exact_mod_cast hz,hv'⟩
  · rintro ⟨rfl,rfl⟩
    simp

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
