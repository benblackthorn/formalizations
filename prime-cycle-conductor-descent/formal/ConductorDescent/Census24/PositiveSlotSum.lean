module

public import ConductorDescent.Census24.PositiveScore

/-!
# From physical counts to signed slots

Writing each multiplicity as a sum over slots turns the
difference of the two opposite columns into the signs of
the selected mask.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

private theorem counted (p : ℕ → Bool) :
    ((List.range 12).countP p : ℤ) = ∑ s ∈ range 12, if p s then (1 : ℤ) else 0 := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  generalize List.range 12 = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    cases p a <;> simp [add_comm]

variable {x j : ℕ}

private theorem single (hg : Parity.Good (Parity.read x)) (hj : j < 2)
    (l : List ℕ) (z : ℕ × ℕ) (a : ℕ) (b : Bool) :
    ∑ d, (part x j a b d : ℤ) * ((entry l z d.val : ℤ)-1610) =
      ∑ s ∈ range 12,
        if pick a s = b then (sequence (letters x j) l z s : ℤ)-1610 else 0 := by
  simp only [part, counted, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [Grid.cyclic_sum]
  have hl : letter x j s < 25 := by
    apply letter_small (x := x) (j := j)
    have h : s < (letters x j).length := by rwa [letters_length hg hj, ← mem_range]
    rw [letter, List.getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem _
  rw [sum_eq_single (letter x j s)]
  · simp only [ZMod.val_natCast_of_lt hl, beq_self_eq_true, Bool.true_and, beq_iff_eq,
      ite_mul, one_mul, zero_mul]
    rfl
  · intro d hd hne
    rw [ZMod.val_natCast_of_lt (mem_range.mp hd)]
    simp [Ne.symm hne]
  exact fun h => (h (mem_range.mpr hl)).elim

theorem slot_sum (hg : Parity.Good (Parity.read x)) (hj : j < 2)
    (l : List ℕ) (z : ℕ × ℕ) (a : ℕ) :
    ∑ d, ((part x j a true d : ℤ) - part x j a false d) * ((entry l z d.val : ℤ)-1610) =
      score (sequence (letters x j) l z) a := by
  simp only [sub_mul, sum_sub_distrib, single hg hj l z a]
  rw [← sum_sub_distrib, score]
  apply sum_congr rfl
  intro s hs
  cases pick a s <;> simp

end ConductorDescent.Pentagon.Positive
