module

public import ConductorDescent.Applications.TimeConjugation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Reading shift equations from a mixed bin

Squaring the relation at step four and using the relation at step
three determines the relative time displacement. Independent
choices of the two primitive frequencies suffice.
-/

public section

namespace ConductorDescent.Progression

open BinaryOverlap

variable {K : Type*} [Field K] [CharP K 5] {ω r u : K} {τ σ : ZMod 29}

theorem shift_equation (hω : IsPrimitiveRoot ω 29) (hu : u ≠ 0)
    (h : r + u = 0) (hr : r ^ 2 = χ ω τ ^ 3 * bar K r ^ 2)
    (he : u = χ ω σ ^ 2 * bar K u) : 4 * σ = 3 * τ := by
  have ht : χ ω τ ^ 3 = χ ω σ ^ 4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ((map_ne_zero (bar K)).mpr hu))
    rw [eq_neg_of_add_eq_zero_left h, map_neg, neg_sq, neg_sq] at hr
    rw [← hr, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← mul_pow, ← he]
  have hh : χ ω (4 * σ) = χ ω (3 * τ) := by
    simpa only [Nat.cast_ofNat] using (char_smul hω 4 σ).trans
      (ht.symm.trans (char_smul hω 3 τ).symm)
  exact (ZMod.val_injective _) (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hh)

theorem incompatible (ht : τ ≠ 0) (h : 4 * σ = 3 * τ) (h' : 4 * (-τ) = 3 * σ) :
    False := by
  have hn : (25 : ZMod 29) ≠ 0 := by decide
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have he : (25 : ZMod 29) * τ = 0 := by
    linear_combination -3 * h - 4 * h'
  exact ht ((mul_eq_zero.mp he).resolve_left hn)

end ConductorDescent.Progression
