module

public import RFT31P17UniformResidues

public import Mathlib.RingTheory.RootsOfUnity.Minpoly

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Mu12Lift

/-- Ring of complex algebraic integers. -/
abbrev Integers := integralClosure ℤ ℂ

/-- Integral coefficients in original lag order, including the origin. -/
@[expose] def origin (h : Time) : ℤ :=
  if h = 0 then 26 else -1

/-- The polynomial weight with inverse powers represented by nonnegative powers.
    No coefficient identity for the actual shores is assumed here. -/
@[expose] noncomputable def weight {R : Type*} [CommRing R] (a₁ a₂ : Time → ℤ)
    (ξ ω t : R) (k : Time) : R :=
  ∑ h : Time, ((origin h : R) + (1 + 2 * ξ) *
    ((a₁ h : R) * (t - t ^ 11) + (a₂ h : R) * (t ^ 2 - t ^ 10))) *
      (ω ^ k.val) ^ h.val

theorem map_weight {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a₁ a₂ : Time → ℤ) (ξ ω t : R) (k : Time) :
    f (weight a₁ a₂ ξ ω t k) = weight a₁ a₂ (f ξ) (f ω) (f t) k := by
  simp [weight, map_sum, map_ofNat]

/-- Primitive root of positive order viewed as an algebraic integer. -/
@[expose] def liftRoot {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    Integers :=
  ⟨z, hz.isIntegral hn⟩

/-- Twelfth root of unity viewed as an algebraic integer. -/
@[expose] def liftPhase {t : ℂ} (ht : t ^ 12 = 1) : Integers :=
  ⟨t, IsIntegral.of_pow (R := ℤ) (x := t) (by decide : 0 < (12 : ℕ))
      (by rw [ht]; exact isIntegral_one)⟩

/-- Ring embedding of the algebraic integers into the complex numbers. -/
abbrev inclusion : Integers →+* ℂ :=
  (integralClosure ℤ ℂ).val.toRingHom

theorem inclusion_injective : Function.Injective inclusion :=
  Subtype.val_injective

theorem liftRoot_pow {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    liftRoot hn hz ^ n = 1 := by
  apply inclusion_injective
  rw [map_pow, map_one]
  exact hz.pow_eq_one

theorem liftPhase_pow {t : ℂ} (ht : t ^ 12 = 1) :
    liftPhase ht ^ 12 = 1 := by
  apply inclusion_injective
  rw [map_pow, map_one]
  exact ht

/-- Fourier weight evaluated on the lifted roots and parameter. -/
@[expose] noncomputable def liftedWeight (a₁ a₂ : Time → ℤ) {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1)
    (k : Time) : Integers :=
  weight a₁ a₂ (liftRoot (by decide) hξ) (liftRoot (by decide) hω) (liftPhase ht) k

theorem inclusion_liftedWeight (a₁ a₂ : Time → ℤ) {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1)
    (k : Time) :
    inclusion (liftedWeight a₁ a₂ hξ hω ht k) = weight a₁ a₂ ξ ω t k := by
  exact map_weight inclusion a₁ a₂ (liftRoot (by decide) hξ) (liftRoot (by decide) hω)
    (liftPhase ht) k

/-- Match the complex polynomial expression to the inverse terms in a
    reciprocal-lag expansion. This is not the actual five-bin expansion. -/
theorem weight_eq_reciprocal (a₁ a₂ : Time → ℤ) (ξ ω : ℂ) {t : ℂ}
    (ht : t ^ 12 = 1) (k : Time) :
    weight a₁ a₂ ξ ω t k =
      ∑ h : Time, ((origin h : ℂ) + (1 + 2 * ξ) *
        ((a₁ h : ℂ) * (t - t⁻¹) + (a₂ h : ℂ) * (t ^ 2 - (t ^ 2)⁻¹))) *
          (ω ^ k.val) ^ h.val := by
  have hn : t ≠ 0 := by
    intro e
    rw [e] at ht
    exact zero_ne_one ((zero_pow (by decide : (12 : ℕ) ≠ 0)).symm.trans ht)
  have e₁ : t ^ 11 = t⁻¹ := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, inv_mul_cancel₀ hn]
    exact ht
  have e₂ : t ^ 10 = (t ^ 2)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [← pow_add, inv_mul_cancel₀ (pow_ne_zero 2 hn)]
    exact ht
  simp only [weight, e₁, e₂]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Mu12Lift
