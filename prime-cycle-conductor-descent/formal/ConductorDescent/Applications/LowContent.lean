module

public import ConductorDescent.Applications.LowDirections
public import ConductorDescent.Applications.NativeOrientation
public import ConductorDescent.Applications.NativeWalks

/-!
# Checking the low row content

Modulo five the zero class has size four, each other class size
zero. The sum of the zero sites modulo nineteen and the orientation
of the zero mask are tested as for the native rows.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Rows satisfying the count congruence at digit d. -/
@[expose]
def residue (b : Bank) (d : ℕ) :=
  walk 5 (color b d) (fun _ => 1) 19 (if d = 0 then 4 else 0)

/-- Digit validity, counts and zero-class conditions. -/
@[expose]
def content (b : Bank) :=
  flip (bad b) &&& every (residue b) 5 &&& sumMask (color b 0) 0 &&&
    flip (gt (color b 0) (reflected b) 19)

variable {b : Bank} {i d : ℕ}

private theorem congruent (h : Valid b i) (hd : d < 5)
    (ht : (residue b d).testBit i = true) :
    (sites (row b i) d).card % 5 = if d = 0 then 4 else 0 := by
  have hn : (if d = 0 then 4 else 0 : ℕ) < 5 := by split <;> decide
  rw [residue, walk_bit h.1 (by simp) hn, sum_nineteen] at ht
  simp only [at_site h hd] at ht
  rwa [sites, Finset.card_filter]

private theorem counts_ok (h : Valid b i) (ht : ∀ d < 5, (residue b d).testBit i = true) :
    Good (row b i) := by
  intro d
  have he := congruent h d.val_lt (ht _ d.val_lt)
  rw [ZMod.natCast_zmod_val] at he
  by_cases hd : d = 0
  · subst d
    rw [ZMod.val_zero, ite_eq_left rfl] at he
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right (mt (ZMod.val_eq_zero _).mp hd)] at he
  rw [ite_eq_right hd, Nat.add_zero]
  exact Nat.dvd_of_mod_eq_zero he

theorem content_ok (hi : i < width) (hc : (content b).testBit i = true) :
    Valid b i ∧ Good (row b i) ∧ centre (row b i) 0 = 0 ∧
      zeroCode (row b i) ≤ zeroCode (reverse (row b i)) := by
  simp only [content, Nat.testBit_and, Bool.and_eq_true, flip_bit hi, Bool.not_eq_true',
    every_bit hi] at hc
  obtain ⟨⟨⟨hb, ht⟩, hz⟩, hr⟩ := hc
  have h : Valid b i := ⟨hi, hb⟩
  refine ⟨h, counts_ok h ht, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using centre_eq h (by decide : 0 < 5) (by decide : 0 < 19) hz
  rw [← direct_code h, ← reflected_code h]
  exact Nat.le_of_not_gt fun hn =>
    Bool.false_ne_true (hr.symm.trans ((polarity hi).mpr hn))

end ConductorDescent.Nineteen.Low.Check
