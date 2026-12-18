module

public import ConductorDescent.Applications.TwinGrouping

/-!
# Canonical ten-sets

An affine map between two centred ten-sets fixes the
origin. Minimizing the membership number then makes the
representative unique.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples OddCatalog

/-- A centred ten-set with the least membership number among its dilates. -/
structure Normal (L : Part) : Prop where
  card : L.card = 10
  center : ∑ x ∈ L, x = 0
  least : ∀ a : ZMod 29, a ≠ 0 → index L ≤ index (pull a 0 L)

variable {i : ℕ} {L M : Part} {a b : ZMod 29}

theorem Normal.allowed (h : Normal L) : Allowed L := by rw [Allowed, h.card]; decide

theorem Normal.unique (h : Normal L) (g : Normal M)
    (ha : a ≠ 0) (he : pull a b L = M) : L = M := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hb := pull_origin h.allowed ha h.center g.center he
  subst b
  have h₁ := h.least a ha
  rw [he] at h₁
  have h₂ := g.least a⁻¹ (inv_ne_zero ha)
  rw [← he, pull_twice, mul_zero, add_zero, mul_inv_cancel₀ ha, pull_id] at h₂
  rw [he] at h₂
  exact index_inj (le_antisymm h₁ h₂)

theorem normal_seed (hi : i < 24739) : Normal (seed i) := by
  have hb : i < width := hi.trans_le (by decide)
  constructor
  · exact (bit_size hb (by decide : 10 < 30)).mp (prepared.1.symm ▸ mask_bit hi)
  · apply bit_center hb
    have h := mask_bit hi
    rw [← prepared.2.1, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  apply bit_least hb
  rw [prepared.2.2, Nat.zero_testBit]

end ConductorDescent.Twin
