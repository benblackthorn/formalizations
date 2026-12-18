module

public import ConductorDescent.NineMotion.Unequal.Records.Mass

/-!
# Validity of the proposed rows

The size and centering tests describe admissible masks. A
conflict with a chosen hole would mean that some second-factor
site lies in the blocked difference set.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Triples Finset

/-- Numerical information verified by the page test. -/
structure Verified (P : Bank) (n k l h : ℕ) : Prop where
  width_le : n ≤ width
  count : k ≤ n
  bound : h < 2 ^ 29
  range : l ≤ h
  tests : data P n = true
  initial : keep P n = 2 ^ k - 1
  ordered : order P n l h = true

variable {i n k l h : ℕ} {P : Bank}

theorem verify (ht : checked P n k l h = true) : Verified P n k l h := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩ := ht
  exact ⟨ha,hb,hc,hd,he,hf,hg⟩

theorem complete_bit {x : ℕ} (hi : i < n) (h : x = 2 ^ n - 1) : x.testBit i = true := by
  rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

private theorem vacant_bit (hi : i < width) (h : conflict P = 0) :
    read (field P 0) i ⊆ free (read (field P 58) i) (read (field P 29) i) := by
  intro y hy
  rw [free, mem_compl, mem_differenceSet]
  rintro ⟨t, ht, x, hx, rfl⟩
  have hb : (conflict P).testBit i = true := by
    rw [conflict, Plane.anyBit_iff]
    refine ⟨t.val, t.val_lt, ?_⟩
    rw [Nat.testBit_and, Bool.and_eq_true, above_bit hi (by decide) t.val_lt,
      ZMod.natCast_zmod_val, differenceCount_pos]
    exact ⟨mem_read.mp ht, mem_differenceSet.mpr ⟨_, hy, _, hx, sub_sub_cancel x t⟩⟩
  rw [h, Nat.zero_testBit] at hb
  exact Bool.false_ne_true hb

theorem Verified.valid (hv : Verified P n k l h) (hi : i < n) : Valid (record P i) := by
  have hw := hi.trans_le hv.width_le
  have ht := hv.tests
  simp only [data, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := ht
  have h₁ := complete_bit hi ha
  have h₂ := complete_bit hi hb
  have h₃ := complete_bit hi hc
  have h₄ := complete_bit hi hd
  rw [size, bit_size hw (by decide)] at h₁
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Nat.testBit_and,
    Bool.and_eq_true, Bool.and_eq_true] at h₂
  simp only [size] at h₂
  rw [bit_size hw (by decide), bit_size hw (by decide), bit_size hw (by decide),
    bit_size hw (by decide)] at h₂
  rw [Nat.testBit_and, Bool.and_eq_true] at h₃ h₄
  have he' : smaller (field P 29) = 0 := he
  refine ⟨?_, bit_center hw h₄.1, ⟨h₁, bit_center hw h₃.1, bit_least hw ?_⟩,
    ?_, vacant_bit hw hf⟩
  · simp only [record]
    omega
  · rw [he', Nat.zero_testBit]
  simp only [record]
  omega

theorem Verified.short (hv : Verified P n k l h) (hi : i < n)
    (hs : mass (record P i).2.1 (record P i).2.2 ≤ limit (record P i).2.2) : i < k := by
  have hb : (keep P n).testBit i = true := (keep_bit hi hv.width_le).mpr hs
  rwa [hv.initial, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hb

end ConductorDescent.NineMotion.Unequal
