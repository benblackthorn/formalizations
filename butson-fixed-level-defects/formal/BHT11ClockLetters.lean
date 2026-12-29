module

public import BHT11ClockDetect

import BHC5LiteralClock

public section

/-! The very same s acts on both letters. No surjectivity onto
all independent unit pairs, and no equality on arbitrary arrays. -/
noncomputable section
open Butson.SheetMeasure Butson.FourierLetter
namespace Butson.PrimeClock

variable {I : Type} [Fintype I] {q p r : ℕ} [NeZero q] [NeZero p] {η : ℂ}

omit [Fintype I] [NeZero q] in
theorem paired_root (he : IsPrimitiveRoot η p) (h : p ∣ q)
    (H : Matrix I I ℂ) (roots : ∀ i j, H i j ^ q = 1) :
    ∀ x y, paired (p := p) (r := r) H η x y ^ q = 1 := by
  intro x y
  have ep : wave η x.2 y.2 ^ p = 1 := by
    rw [wave, ← Finset.prod_pow]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [Partial.tone_pow he, ZMod.natCast_self, zero_mul]
    simp [tone]
  rw [paired, Matrix.of_apply, mul_pow, roots, one_mul]
  obtain ⟨k, hk⟩ := h
  rw [hk, pow_mul, ep, one_pow]

end Butson.PrimeClock
end
