module

public import ConductorDescent.Interval.Incidence

/-!
# Additive notation for the quotient labels

Represent a cycle by the common pth power of its letters, which is
itself a letter. This realizes the quotient by the pth roots without
choosing a generator. Multiplication by every positive integer below
the least prime of the alphabet is injective on the labels.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

/-- A label is the common pth power of the letters of a slot. -/
abbrev Label (k : ℕ) := Additive ↥(rootsOfUnity k ℂ)

variable {k : ℕ}

/-- Read the multiplicative value of the additive label. -/
@[expose]
noncomputable def value (x : Label k) : ℂ := x.toMul.val.val

theorem value_injective : Function.Injective (value (k := k)) :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext (Units.ext h))

theorem value_zero : value (0 : Label k) = 1 := rfl

theorem value_sub (x y : Label k) : value (x - y) = value x / value y := by
  exact Units.val_div_eq_div_val x.toMul.val y.toMul.val

/-- Regard a letter as an additive label. -/
@[expose]
noncomputable def read (hk : k ≠ 0) {z : ℂ} (hz : IsLetter k z) : Label k :=
  Additive.ofMul ⟨Units.mk0 z (letter_ne_zero hk hz), (mem_rootsOfUnity' k _).mpr hz⟩

theorem value_read (hk : k ≠ 0) {z : ℂ} (hz : IsLetter k z) : value (read hk hz) = z :=
  rfl

theorem multiple (x : Label k) : k • x = 0 :=
  Additive.toMul.injective (Subtype.ext ((mem_rootsOfUnity _ _).mp x.toMul.property))

theorem small_multiple {m : ℕ} (pos : m ≠ 0) (lt : m < k.minFac) {x : Label k}
    (h : m • x = 0) : x = 0 := by
  have common := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (multiple x))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  rw [(Nat.coprime_of_lt_minFac pos lt).gcd_eq_one] at common
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp common

end ConductorDescent.Interval.Labels
