module

public import Cyc22PrimeElevenFourierInverseComposition

public section

/-! Positive evaluation on the two original C22 CRT keys and the exact single-frequency
dephasing, without replacing the root. The inverse-power readback uses the negative exponent at
the unchanged physical key. No count, lattice, or Paley classification. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22CanonicalElevenNonzero

/-- Prime character evaluated by raising the root to the residue representative. -/
@[expose] def c22R2PrimeCharacter {K : Type*} [Field K] (ξ : K) (z : ZMod 11) : K :=
  ξ ^ z.val

theorem c22R2PrimeCharacter_ne_zero {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (z : ZMod 11) : c22R2PrimeCharacter ξ z ≠ 0 :=
  pow_ne_zero _ (hξ.ne_zero (by decide))

theorem c22R2PrimeCharacter_add {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (z w : ZMod 11) :
    c22R2PrimeCharacter ξ (z + w) = c22R2PrimeCharacter ξ z * c22R2PrimeCharacter ξ w := by
  unfold c22R2PrimeCharacter
  calc
    _ = ξ ^ ((z.val + w.val) % 11) :=
      congrArg (fun k : ℕ => ξ ^ k) (ZMod.val_add z w)
    _ = ξ ^ (z.val + w.val) := by
      simpa only [hξ.eq_orderOf] using pow_mod_orderOf ξ (z.val + w.val)
    _ = _ := pow_add ξ z.val w.val

theorem c22R2_pow_mul_val {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (z w : ZMod 11) :
    ξ ^ (z.val * w.val) = c22R2PrimeCharacter ξ (z * w) := by
  unfold c22R2PrimeCharacter
  calc
    _ = ξ ^ ((z.val * w.val) % 11) := by
      simpa only [hξ.eq_orderOf] using (pow_mod_orderOf ξ (z.val * w.val)).symm
    _ = _ := congrArg (fun k : ℕ => ξ ^ k) (ZMod.val_mul z w).symm

private theorem c22R2PrimeCharacter_neg {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (z : ZMod 11) :
    c22R2PrimeCharacter ξ (-z) = (c22R2PrimeCharacter ξ z)⁻¹ := by
  have h := (c22R2PrimeCharacter_add hξ (-z) z).symm
  have hPair : c22R2PrimeCharacter ξ (-z) * c22R2PrimeCharacter ξ z = 1 := by
    simpa only [neg_add_cancel, c22R2PrimeCharacter, ZMod.val_zero, pow_zero] using h
  calc
    c22R2PrimeCharacter ξ (-z) =
        c22R2PrimeCharacter ξ (-z) *
          (c22R2PrimeCharacter ξ z * (c22R2PrimeCharacter ξ z)⁻¹) := by
      rw [mul_inv_cancel₀ (c22R2PrimeCharacter_ne_zero hξ z), mul_one]
    _ = _ := by rw [← mul_assoc, hPair, one_mul]

theorem c22R2_inversePower_eq_negativeCharacter {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (x y : ZMod 11) :
    (ξ⁻¹) ^ (x.val * y.val) = c22R2PrimeCharacter ξ (-(x * y)) := by
  rw [inv_pow, c22R2_pow_mul_val hξ, c22R2PrimeCharacter_neg hξ]

private theorem c22R2_fourierEval_eq_character_sum {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (b : ZMod 11 → K) (y : ZMod 11) :
    fourierEval ξ b y = ∑ x : ZMod 11, b x * c22R2PrimeCharacter ξ (x * y) := by
  unfold fourierEval
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Nat.mul_comm y.val x.val, c22R2_pow_mul_val hξ x y]

theorem c22R2TwoSite_fourierEval {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (b : ZMod 11 → K) (x₀ x₁ : ZMod 11) (hNe : x₀ ≠ x₁)
    (hOff : ∀ x, x ≠ x₀ → x ≠ x₁ → b x = 0) (y : ZMod 11) :
    fourierEval ξ b y =
      b x₀ * c22R2PrimeCharacter ξ (x₀ * y) + b x₁ * c22R2PrimeCharacter ξ (x₁ * y) := by
  rw [c22R2_fourierEval_eq_character_sum hξ]
  calc
    _ = ∑ x ∈ ({x₀, x₁} : Finset (ZMod 11)), b x * c22R2PrimeCharacter ξ (x * y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      have hx₀ : x ≠ x₀ := fun h => hx (by simp [h])
      have hx₁ : x ≠ x₁ := fun h => hx (by simp [h])
      rw [hOff x hx₀ hx₁, zero_mul]
    _ = _ := Finset.sum_pair hNe

/-- Remove the missing Fourier key and retain the exact common phase. -/
theorem c22R2TwoSite_fourierEval_phase {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (b : ZMod 11 → K) (x₀ x₁ y₀ : ZMod 11) (hNe : x₀ ≠ x₁)
    (hOff : ∀ x, x ≠ x₀ → x ≠ x₁ → b x = 0)
    (hMissing : fourierEval ξ b y₀ = 0) (h : ZMod 11) :
    fourierEval ξ b (y₀ + h) =
      (b x₁ * c22R2PrimeCharacter ξ (x₁ * y₀)) * c22R2PrimeCharacter ξ (x₀ * h) *
        (c22R2PrimeCharacter ξ ((x₁ - x₀) * h) - 1) := by
  let C := b x₁ * c22R2PrimeCharacter ξ (x₁ * y₀)
  have hBase : b x₀ * c22R2PrimeCharacter ξ (x₀ * y₀) = -C := by
    apply eq_neg_of_add_eq_zero_left
    exact (c22R2TwoSite_fourierEval hξ b x₀ x₁ hNe hOff y₀).symm.trans hMissing
  have h₀ : c22R2PrimeCharacter ξ (x₀ * (y₀ + h)) =
      c22R2PrimeCharacter ξ (x₀ * y₀) * c22R2PrimeCharacter ξ (x₀ * h) := by
    rw [mul_add, c22R2PrimeCharacter_add hξ]
  have hSplit : x₁ * h = x₀ * h + (x₁ - x₀) * h := by ring
  have h₁ : c22R2PrimeCharacter ξ (x₁ * (y₀ + h)) =
      c22R2PrimeCharacter ξ (x₁ * y₀) *
        (c22R2PrimeCharacter ξ (x₀ * h) * c22R2PrimeCharacter ξ ((x₁ - x₀) * h)) := by
    rw [mul_add, c22R2PrimeCharacter_add hξ (x₁ * y₀), hSplit, c22R2PrimeCharacter_add hξ]
  rw [c22R2TwoSite_fourierEval hξ b x₀ x₁ hNe hOff, h₀, h₁]
  calc
    _ = (b x₀ * c22R2PrimeCharacter ξ (x₀ * y₀)) * c22R2PrimeCharacter ξ (x₀ * h) +
        C * (c22R2PrimeCharacter ξ (x₀ * h) * c22R2PrimeCharacter ξ ((x₁ - x₀) * h)) := by
      dsimp only [C]
      ring
    _ = _ := by
      rw [hBase]
      dsimp only [C]
      ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
