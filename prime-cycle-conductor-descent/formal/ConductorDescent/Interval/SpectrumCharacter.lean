module

public import ConductorDescent.Boundary.Roots
public import Mathlib.Data.ZMod.Basic

/-!
# A character of the prime time quotient

Represent positions by residues. Negating a position conjugates
its character, and a primitive character separates positions.
-/

public section

namespace ConductorDescent.Interval.Spectrum

universe u

open Boundary Finset
open scoped Classical

variable {ℓ : ℕ}

/-- The specified complex character on the cyclic quotient. -/
@[expose]
noncomputable def χ (t : ZMod ℓ) : ℂ := root ℓ ^ t.val

variable [NeZero ℓ]

omit [NeZero ℓ] in
theorem character_zero : χ (0 : ZMod ℓ) = 1 := by simp [χ]

theorem character_add (u v : ZMod ℓ) : χ (u + v) = χ u * χ v := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (root_primitive _ (NeZero.ne ℓ)).pow_eq_one

theorem character_root (u : ZMod ℓ) : χ u ^ ℓ = 1 := by
  rw [χ, pow_right_comm, (root_primitive _ (NeZero.ne ℓ)).pow_eq_one, one_pow]

theorem character_injective : Function.Injective (χ : ZMod ℓ → ℂ) := by
  intro u v h
  have eq := (root_primitive _ (NeZero.ne ℓ)).pow_inj (ZMod.val_lt u) (ZMod.val_lt v) h
  exact (ZMod.natCast_zmod_val u).symm.trans
    ((congrArg Nat.cast eq).trans (ZMod.natCast_zmod_val v))

theorem character_neg (u : ZMod ℓ) : χ (-u) = star (χ u) := by
  rw [star_eq_inv (NeZero.ne ℓ) (character_root u)]
  exact eq_inv_of_mul_eq_one_left (by rw [← character_add, neg_add_cancel, character_zero])

end ConductorDescent.Interval.Spectrum
