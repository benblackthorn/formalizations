module

public import ConductorDescent.Applications.TripleKeys
import ConductorDescent.Applications.TripleMin

/-!
# The proposed sign and dilation are simultaneous minimizers

The same nonzero dilation supplies all eighty bits of the
proposed key. Every key with the opposite sign is strictly
larger, including ties between different dilations.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Sign selected for row i. -/
@[expose]
def label (i : ℕ) : Bool := (field 64).testBit i

/-- Primary comparison key. -/
@[expose]
def primary (i : ℕ) : ℕ := rank (fun j => (best j).testBit i) 80

variable {i d k j : ℕ}

private theorem agree_bit (h : (agrees d k).testBit i = true) (hj : j < k) (hi : i < rows) :
    d.testBit j = (field (60 + j)).testBit i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [agrees, Nat.testBit_and, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh | rfl
    · exact ih h.1 hh
    have he := h.2
    cases hm : d.testBit j
    · rw [ite_eq_right (by simp [hm]), flip_bit (row_width hi), Bool.not_eq_true'] at he
      exact he.symm
    rw [ite_eq_left hm] at he
    exact he.symm

private theorem agree_unique (hi : i < rows) (hd : d < 14) (hj : j < 14)
    (h : (agrees (d + 1) 4).testBit i = true)
    (g : (agrees (j + 1) 4).testBit i = true) : d = j := by
  suffices d + 1 = j + 1 by omega
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 4
  · exact (agree_bit h hn hi).trans (agree_bit g hn hi).symm
  have h₁ : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

private theorem chosen (hi : i < rows) :
    ∃ d < 14, ∀ n, (best n).testBit i = test (item i) (d + 1 : ℕ) (label i) n := by
  have hb := DigitCheck.mask_bit hi
  rw [← data_check.2.2.2.2.2, Plane.anyBit_iff] at hb
  obtain ⟨d, hd, he⟩ := hb
  refine ⟨d, hd, fun n => ?_⟩
  rw [best, Bool.eq_iff_iff, Plane.anyBit_iff]
  constructor
  · rintro ⟨j, hj, hh⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at hh
    obtain rfl := agree_unique hi hd hj he hh.1
    exact (key_column hi _ _ _).symm.trans hh.2
  intro h
  refine ⟨d, hd, ?_⟩
  rw [Nat.testBit_and, he, Bool.true_and, key_column hi]
  exact h

theorem primary_eq (hi : i < rows) :
    ∃ a : ZMod 29, a ≠ 0 ∧ primary i = key (item i) a (label i) := by
  obtain ⟨d, hd, he⟩ := chosen hi
  refine ⟨↑(d + 1 : ℕ), ?_, rank_congr (fun j _ => he j)⟩
  rw [ne_eq, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem optimal (hi : i < rows) {a : ZMod 29} (ha : a ≠ 0) :
    primary i ≤ key (item i) a (label i) ∧
    primary i < key (item i) a (!label i) := by
  have hh := a.val_lt
  have hn : a.val ≠ 0 := mt (ZMod.val_eq_zero _).mp ha
  have h := minimum_check hi (by omega : a.val - 1 < 28)
  rw [violation, Nat.sub_add_cancel (by omega), Nat.testBit_or, Bool.eq_false_iff, ne_eq,
    Bool.or_eq_true, flip_bit (row_width hi), Bool.not_eq_true', not_or,
    gt_bit (row_width hi), Bool.not_eq_false] at h
  rw [gt_bit (row_width hi)] at h
  simp only [key_column hi, flip_bit (row_width hi), ZMod.natCast_zmod_val] at h
  exact ⟨le_of_not_gt h.1, h.2⟩

end ConductorDescent.Triples
