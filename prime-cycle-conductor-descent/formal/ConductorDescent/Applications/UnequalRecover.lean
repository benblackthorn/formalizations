module

public import ConductorDescent.Applications.UnequalTrials
import ConductorDescent.Applications.TwinTrits

/-!
# Covering the admissible signs

Free entries are signed and the trits are centred at one.
Each possible solution occurs in the reconstructed words.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

variable {w p d a n m : ℕ} {M : ℕ → Lanes} {x : Word}

/-- The three values of a signed mask. -/
@[expose]
def Small (r : ZMod 5) := r = 0 ∨ r = 1 ∨ r = -1

private theorem shift {x : ZMod 5} (hx : Small x) :
    (((x + 1).val % 3 : ℕ) : ZMod 5) - 1 = x := by
  rcases hx with rfl | rfl | rfl <;> decide

private theorem parameters (h : Satisfies w p n m M x) (hp : p < w)
    (hd : free w p (pivot w n m M) n ≤ d) (hx : ∀ i < n, Small (x i)) :
    ∃ o < 3 ^ d, ∀ i < n, score w p d (basis w n m d M i)
      (fun j => coeff w p o (ternary w d j)) = x i := by
  let P := pivot w n m M
  obtain ⟨z, hz⟩ := assign w p n P x
  obtain ⟨o, ho, ht⟩ := Twin.all_trits hp (fun j => z j + 1) d
  let y := fun j => coeff w p o (ternary w d j)
  have ha : Assigned w p n P x y := by
    intro j hj hz'
    have hj' : free w p P j < d := lt_of_lt_of_le (free_lt hj hz') hd
    unfold y ternary
    rw [coeff, at_diff, ← coeff, at_mark, mask_bit (field_bound hp ho), ite_eq_left rfl,
      ht _ hj', hz _ hj hz', shift (hx _ hj)]
  refine ⟨o, ho, fun i hi => ?_⟩
  exact (back_score h hp hd ha le_rfl i hi).trans (ite_eq_right (by omega))

theorem reconstruct (h : Satisfies w p 29 44 (matrix a w) x) (hp : p < w)
    (hv : valid a w d = true) (hx : ∀ i < 29, Small (x i)) :
    ∃ o < 3 ^ d, ∀ i < 29, coeff w p o (words a w d i) = x i := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
  have he := mask_bit hp
  rw [← hv.2] at he
  obtain ⟨o, ho, ht⟩ := parameters h hp ((tally_bit hp).mp he).le hx
  refine ⟨o, ho, fun i hi => ?_⟩
  rw [words, OddCatalog.small_eq, coeff, at_total, ← ht i hi, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

end ConductorDescent.Unequal
