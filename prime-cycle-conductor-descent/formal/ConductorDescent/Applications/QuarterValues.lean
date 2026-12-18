module

public import ConductorDescent.Applications.QuarterTable

/-!
# The two comparisons on mask indices

Read only the two entries needed for a proposed real
comparison. For those pairs that pass, the skew correlation
determines which relative orientations remain possible.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Binary Pentagon.Positive

/-- Add one answer from each of the two tables. -/
@[expose]
def evaluate (u v a b : ℕ) := (piece u (a*48) 48 + piece v (b*48) 48) % 2^40

/-- The two tables for parent `x`. -/
@[expose]
noncomputable def realValue (x : ℕ) := evaluate (table x 0) (table x 1)

/-- The cross term for the two masks. -/
@[expose]
noncomputable def skewValue (x a b : ℕ) := (2 * raw oddWeight x 0 1 a b) % 2^40

/-- Complement relative to the indicated target. -/
@[expose]
def counter (goal value : ℕ) := (2^40 + goal - value)%2^40

theorem counter_eq (goal : ℕ) (v : Value) : counter goal v.val = ((goal : Value)-v).val := by
  have hv : v.val ≤ 2^40 + goal := v.val_lt.le.trans (Nat.le_add_right _ _)
  rw [counter, ← ZMod.val_natCast, Nat.cast_sub hv, Nat.cast_add, ZMod.natCast_self,
    zero_add, ZMod.natCast_zmod_val]

theorem real_eq (x : ℕ) {a b : ℕ} (ha : a < 462) (hb : b < 462) :
    realValue x a b = (realScore (build x a b)).val := by
  rw [realValue, evaluate, read_table _ _ ha, read_table _ _ hb, ← ZMod.val_natCast,
    Nat.cast_add, raw_eq evenWeight even_lt, raw_eq evenWeight even_lt,
    realScore, even_build, odd_build]

theorem skew_eq (x a b : ℕ) : skewValue x a b = (skewScore (build x a b)).val := by
  rw [skewValue, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_ofNat,
    raw_eq oddWeight odd_lt, skewScore, even_build, odd_build]

variable {x y a b c d : ℕ} {u v r s : Bool}

theorem real_agreement (ha : a < 462) (hb : b < 462) (hc : c < 462) (hd : d < 462)
    (h : Linked (change u v (build x a b)) (change r s (build y c d))) :
    realValue x a b = counter target (realValue y c d) := by
  have hh := real_pair h
  rw [real_change, real_change, ← eq_sub_iff_add_eq] at hh
  rw [real_eq x ha hb, real_eq y hc hd, counter_eq, hh]

theorem skew_agreement (h : Linked (build x a b) (change false v (build y c d))) :
    skewValue x a b = if v then skewValue y c d else counter 0 (skewValue y c d) := by
  have hh := skew_pair h
  rw [skew_change, ← eq_sub_iff_add_eq] at hh
  cases v <;> simp [skew_eq, counter_eq, hh]

end ConductorDescent.Pentagon.Quarter
