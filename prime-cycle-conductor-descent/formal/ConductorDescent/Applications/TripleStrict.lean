module

public import ConductorDescent.Applications.TripleChoice
import ConductorDescent.Applications.TripleSort

/-!
# Distinct records in strict key order

The high eighty bits hold the proposed key. With equal keys
the low sixty bits distinguish the masks and the role. A
run of equal keys carries just one sign.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Full sort key including both membership words and the role. -/
@[expose]
def complete (i : ℕ) : ℕ := rank (fun j => (fullColumn j).testBit i) 140

variable {i j : ℕ}

private theorem split_rank (i : ℕ) :
    complete i = rank (fun j => (field j).testBit i) 60 + 2 ^ 60 * primary i := by
  have hk (j : ℕ) : fullColumn (60 + j) = best j := by
    rw [fullColumn, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [complete, show 140 = 60 + 80 by decide, rank_split]
  simp_rw [hk]
  refine congrArg (· + 2 ^ 60 * primary i) (rank_congr ?_)
  intro k hk
  rw [fullColumn, ite_eq_left hk]

private theorem step (hi : i + 1 < rows) : complete i < complete (i + 1) := by
  have h := DigitCheck.mask_bit (by omega : i < rows - 1)
  rw [← order_check, gt_bit (row_width (by omega))] at h
  simp only [Nat.testBit_shiftRight, Nat.add_comm 1 i] at h
  exact h

theorem complete_lt (h : i < j) (hj : j < rows) : complete i < complete j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · exact (ih h' (by omega)).trans (step hj)
    exact step hj

theorem primary_mono (h : i ≤ j) (hj : j < rows) : primary i ≤ primary j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have he := complete_lt h hj
  rw [split_rank, split_rank] at he
  have hb := rank_bound (fun k => (field k).testBit j) 60
  omega

private theorem signs (hi : i + 1 < rows) (he : primary i = primary (i + 1)) :
    label i = label (i + 1) := by
  by_contra hn
  have hf : (((field 64 >>> 1) ^^^ field 64) &&& DigitCheck.mask (rows - 1) &&&
      flip (gt (fun j => best j >>> 1) best 80)).testBit i = false := by
    rw [sign_check, Nat.zero_testBit]
  have hh : ((field 64).testBit (i + 1) ^^ (field 64).testBit i) = true := by
    exact (by decide : ∀ a b : Bool, a ≠ b → (b ^^ a) = true) _ _ hn
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.add_comm 1, hh, DigitCheck.mask_bit (by omega), Bool.true_and, Bool.true_and,
    flip_bit (row_width (by omega)), Bool.not_eq_false', gt_bit (row_width (by omega))] at hf
  simp only [Nat.testBit_shiftRight, Nat.add_comm 1 i] at hf
  exact (show primary i < primary (i + 1) from hf).ne he

theorem primary_sign (hi : i < rows) (hj : j < rows) (he : primary i = primary j) :
    label i = label j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi he.symm (by omega)).symm
  induction j with
  | zero =>
    have : i = 0 := by omega
    rw [this]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · rfl
    have hu := primary_mono (Nat.le_of_lt_succ h') (by omega)
    have hd := primary_mono (Nat.le_succ j) hj
    have hh : primary i = primary j := le_antisymm hu (hd.trans he.ge)
    exact (ih (by omega) hh (by omega)).trans (signs hj (hh.symm.trans he))

theorem complete_ext (h : item i = item j) (he : primary i = primary j) :
    complete i = complete j := by
  rw [split_rank, split_rank, he]
  refine congrArg (· + 2 ^ 60 * primary j) (rank_congr ?_)
  intro k hk
  by_cases hl : k < 29
  · have hx := Finset.ext_iff.mp (congrArg (fun x : Record => x.1.1) h) (k : ZMod 29)
    change (k : ZMod 29) ∈ read left i ↔ (k : ZMod 29) ∈ read left j at hx
    rw [mem_read, mem_read, ZMod.val_natCast_of_lt hl, left] at hx
    exact Bool.eq_iff_iff.mpr hx
  by_cases hr : k < 58
  · have hx := Finset.ext_iff.mp (congrArg (fun x : Record => x.1.2) h) (↑(k - 29 : ℕ))
    change (↑(k - 29 : ℕ)) ∈ read right i ↔ (↑(k - 29 : ℕ)) ∈ read right j at hx
    rw [mem_read, mem_read, ZMod.val_natCast_of_lt (by omega), right, small_eq,
      Nat.add_sub_cancel' (by omega)] at hx
    exact Bool.eq_iff_iff.mpr hx
  have eq : role i = role j := congrArg Prod.snd h
  have hbit (p : ℕ) : ((field 58).testBit p && (field 59).testBit p) = false := by
    rw [← Nat.testBit_and, data_check.2.2.2.2.1, Nat.zero_testBit]
  have hx := hbit i
  have hy := hbit j
  unfold role at eq
  rcases (show k = 58 ∨ k = 59 by omega) with rfl | rfl <;>
    revert eq hx hy <;> generalize (field 58).testBit i = a <;>
    generalize (field 59).testBit i = b <;> generalize (field 58).testBit j = c <;>
    generalize (field 59).testBit j = d <;> decide +revert

end ConductorDescent.Triples
