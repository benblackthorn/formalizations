module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orthogonality on the twenty-nine time sites

The character takes values in any field admitting a primitive
twenty-ninth root. A shift by one proves orthogonality directly.
-/

public section

namespace ConductorDescent.BinaryOverlap

variable {K : Type*} [Field K] {ω : K}

/-- The additive character indexed by a chosen root. -/
@[expose]
def χ (ω : K) (t : ZMod 29) := ω ^ t.val

theorem char_zero : χ ω 0 = 1 := by rw [χ, ZMod.val_zero, pow_zero]

theorem char_add (hω : IsPrimitiveRoot ω 29) (s t : ZMod 29) :
    χ ω (s + t) = χ ω s * χ ω t := by
  rw [χ, χ, χ, ZMod.val_add, ← pow_eq_pow_mod _ hω.pow_eq_one, pow_add]

theorem char_smul (hω : IsPrimitiveRoot ω 29) (k : ℕ) (t : ZMod 29) :
    χ ω ((k : ZMod 29) * t) = (χ ω t) ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul, char_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, char_add hω, ih, pow_succ]

private theorem char_ne_one (hω : IsPrimitiveRoot ω 29) {t : ZMod 29} (ht : t ≠ 0) :
    χ ω t ≠ 1 := by
  intro he
  have hm := (hω.pow_eq_one_iff_dvd _).mp he
  exact (ZMod.val_lt t).not_ge (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero t).mp ht)) hm)

theorem orthogonal (hω : IsPrimitiveRoot ω 29) (t : ZMod 29) :
    ∑ j : ZMod 29, χ ω (j * t) = if t = 0 then (↑(29 : ℕ) : K) else 0 := by
  by_cases ht : t = 0
  · simp only [ht, mul_zero, char_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ite_true]
  rw [ite_eq_right ht]
  have he := Equiv.sum_comp (Equiv.addRight (1 : ZMod 29)) (fun j => χ ω (j * t))
  simp only [Equiv.coe_addRight, add_mul, one_mul, char_add hω, ← Finset.sum_mul] at he
  by_contra hn
  exact char_ne_one hω ht (mul_left_cancel₀ hn (he.trans (mul_one _).symm))

end ConductorDescent.BinaryOverlap
