module

public import ConductorDescent.Applications.QuarterChange
public import ConductorDescent.Applications.QuarterSlots

/-!
# The signed slots above a parity row

A chosen slot contributes one and an omitted slot
contributes minus one. Their sum at a digit is exactly
the difference of the two child multiplicities.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Pentagon.Positive

/-- The digit in one slot of a parity column. -/
@[expose]
def label (x j i : ℕ) : Digit 5 := letter x j i

/-- Contribution of slot `i` for the choice `a`. -/
@[expose]
noncomputable def sign (a i : ℕ) : ℤ := if pick a i then 1 else -1

private theorem order_bound (x j : ℕ) {d : ℕ} (h : d ∈ order x j) : d < 25 := by
  simp only [order] at h
  split at h
  · rename_i e he
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_range.mp (List.mem_of_find?_eq_some he)
    exact List.mem_range.mp (List.mem_of_mem_erase hm)
  exact List.mem_range.mp h

theorem letter_val (x j i : ℕ) : (label x j i).val = letter x j i := by
  apply ZMod.val_natCast_of_lt
  rw [letter, List.getD_eq_getElem?_getD]
  cases he : (letters x j)[i]? with
  | none => decide
  | some d =>
    have hm := List.mem_of_getElem? he
    rw [letters, List.mem_flatMap] at hm
    obtain ⟨e,ha,hb⟩ := hm
    rw [(List.mem_replicate.mp hb).2]
    exact order_bound x j ha

private theorem count (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).countP p : ℤ) = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, Nat.cast_add, ih, Finset.sum_range_succ]
    cases he : p n <;> simp [he]

private theorem difference (x j a : ℕ) (d : Digit 5) :
    (part x j a true d : ℤ) - part x j a false d = signed (label x j) (sign a) 12 d := by
  rw [part, part, count, count, signed, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : letter x j i = d.val ↔ label x j i = d := by
    rw [← letter_val, (ZMod.val_injective (5*5)).eq_iff]
  by_cases hl : label x j i = d <;> cases he : pick a i <;> simp [sign, he, hh, hl]

theorem even_build (x a b : ℕ) :
    evenPart (build x a b) = signed (label x 0) (sign a) 12 :=
  funext (difference x 0 a)

theorem odd_build (x a b : ℕ) :
    oddPart (build x a b) = signed (label x 1) (sign b) 12 :=
  funext (difference x 1 b)

end ConductorDescent.Pentagon.Quarter
