module

public import ConductorDescent.Applications.UnequalTest
import ConductorDescent.Applications.DigitLast

/-!
# Why the two rejection checks suffice

The last pivot excludes a solution with constant one.
In the other case assign the signs on the free sites and
read the solution back in the indicated lane.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

variable {w p o n d : ℕ} {M : ℕ → Lanes} {z : Word}

private theorem recovered (hp : p < w) (ho : o < 2 ^ d) (i : ℕ) :
    coeff w p o (recover w n d M i) =
      score w p d (basis w n 30 d M i)
        (fun j => coeff w p o (Refinement.signs w d j)) := by
  rw [recover, coeff, at_total, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

theorem reject (h : Satisfies w p (n + 1) 30 M z) (hp : p < w) (hz : z n = 1)
    (hs : ∀ i < n + 1, z i = 1 ∨ z i = -1) (hh : solved w n d M = true) : False := by
  have hn := h.no_final hp hz
  simp only [solved, Bool.and_eq_true, beq_iff_eq] at hh
  have he := mask_bit hp
  rw [← hh.1, Nat.testBit_or, hn, Bool.false_or] at he
  obtain ⟨r, hr, ht⟩ := Plane.anyBit_iff.mp he
  have hf := ((tally_bit hp).mp ht).le.trans (Nat.le_of_lt_succ hr)
  obtain ⟨o, ho, hx⟩ := Refinement.binary_parameters h hp hf (fun i hi _ => hs i hi)
  have hq := field_bound hp ho
  have hv := mask_bit hq
  rw [← hh.2, Nat.testBit_or, repeat_bit hp ho, hn, Bool.or_false, bad] at hv
  obtain ⟨i, hi, hi'⟩ := Plane.anyBit_iff.mp hv
  have hi'' := hs i hi
  rw [← hx i hi, ← recovered hp ho] at hi''
  exact Solo.sign_ok hq hi'' hi'

end ConductorDescent.Unequal
