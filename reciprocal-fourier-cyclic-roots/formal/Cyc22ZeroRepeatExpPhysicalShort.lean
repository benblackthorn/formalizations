module

public import Cyc22ZeroRepeatExpPhysicalLong

import Mathlib.Algebra.Polynomial.Div

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial

/-- Original cleared exponent: subtract the two physical ordered products
from 200. The separate bounds ensure neither natural subtraction clips. -/
@[expose] def pairedExponent (y₁ y₂ i j : F) : ℕ :=
  200 - y₁.val*i.val - y₂.val*j.val

theorem physicalProduct_le_100 (a b : F) : a.val*b.val ≤ 100 := by
  have ha : a.val ≤ 10 := Nat.lt_succ_iff.mp (ZMod.val_lt a)
  have hb : b.val ≤ 10 := Nat.lt_succ_iff.mp (ZMod.val_lt b)
  exact Nat.mul_le_mul ha hb

theorem pairedExponent_cast (y₁ y₂ i j : F) :
    (pairedExponent y₁ y₂ i j : F) = 200 - y₁*i - y₂*j := by
  have h₁ := physicalProduct_le_100 y₁ i
  have h₂ := physicalProduct_le_100 y₂ j
  unfold pairedExponent
  rw [Nat.cast_sub (by omega : y₂.val*j.val ≤ 200 - y₁.val*i.val),
    Nat.cast_sub (by omega : y₁.val*i.val ≤ 200)]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; rfl

/-- The exact exponent difference after substitution by the same S as the long
matrix. Interchanging i and j interchanges the two terms; no reordering is
introduced in the definition. -/
@[expose] noncomputable def physicalShortAfter (y₁ y₂ i j : F) : F[X] :=
  (expPoly8 1)^(pairedExponent y₁ y₂ i j) - (expPoly8 1)^(pairedExponent y₁ y₂ j i)

/-- The exact ordered short bracket has no constant term. -/
theorem physicalShort_dvd (y₁ y₂ i j : F) : X ∣ physicalShortAfter y₁ y₂ i j := by
  apply X_dvd_iff.mpr
  rw [physicalShortAfter, coeff_sub, expPoly8_pow_coeff _ (by decide : 0 < 9),
    expPoly8_pow_coeff _ (by decide : 0 < 9)]
  simp [expPoly8_coeff]

/-- Through grade five the short bracket can be read using the safe truncated
exponentials at the two exact signed physical exponents. -/
theorem physicalShort_low (y₁ y₂ i j : F) {d : ℕ} (hd : d ≤ 5) :
    (physicalShortAfter y₁ y₂ i j).coeff d =
      (expPoly8 (200 - y₁*i - y₂*j) - expPoly8 (200 - y₁*j - y₂*i)).coeff d := by
  have low : d < 9 := by omega
  rw [physicalShortAfter, coeff_sub, coeff_sub,
    expPoly8_pow_coeff _ low, expPoly8_pow_coeff _ low,
    pairedExponent_cast, pairedExponent_cast]

/-- Multiplying by the true short bracket raises the long comparison's
precision from X^15 to X^16. The common coefficient 4 is retained. -/
theorem physicalPaired_long_difference (z L : Fin 5 → F) (y₁ y₂ i j : F) :
    X^16 ∣ C (4 : F) * (physicalLongAfter z L).det * physicalShortAfter y₁ y₂ i j -
      C (4 : F) * (exp8 z L).det * physicalShortAfter y₁ y₂ i j := by
  obtain ⟨D, hD⟩ := physicalLong_det_difference z L
  obtain ⟨B, hB⟩ := physicalShort_dvd y₁ y₂ i j
  refine ⟨C (4 : F) * D * B, ?_⟩
  calc
    _ = C (4 : F) * ((physicalLongAfter z L).det - (exp8 z L).det) *
        physicalShortAfter y₁ y₂ i j := by ring
    _ = _ := by rw [hD, hB]; ring

end RF.CyclicRootRoles.At22.ZeroRepeat
