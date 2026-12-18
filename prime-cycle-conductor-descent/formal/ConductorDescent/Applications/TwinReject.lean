module

public import ConductorDescent.Applications.TwinData
import ConductorDescent.Applications.DigitLast

/-!
# The two tests exclude all sign solutions

A solution with last coordinate one rules out the last
pivot. The check then bounds the number of free coordinates
by two. Assigning signs to them determines the whole vector.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

variable {w p o : ℕ} {M : ℕ → Lanes} {z : Word}

private theorem recovered (hp : p < w) (ho : o < 4) (i : ℕ) :
    coeff w p o (recover w M i) =
      score w p 2 (basis w 11 14 2 M i)
        (fun j => coeff w p o (Refinement.signs w 2 j)) := by
  rw [recover, coeff, at_total, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

theorem reject (h : Satisfies w p 11 14 M z) (hp : p < w) (hz : z 10 = 1)
    (hs : ∀ i < 11, z i = 1 ∨ z i = -1) (hh : solved w M = true) : False := by
  have hn := h.no_final hp hz
  simp only [solved, Bool.and_eq_true, beq_iff_eq] at hh
  have he := mask_bit hp
  rw [← hh.1, Nat.testBit_or, Nat.testBit_or, hn, Bool.false_or, Bool.or_eq_true,
    tally_bit hp, tally_bit hp] at he
  have hf : free w p (pivot w 11 14 M) 11 ≤ 2 := by omega
  obtain ⟨o, ho, hx⟩ := Refinement.binary_parameters h hp hf (fun i hi _ => hs i hi)
  change o < 4 at ho
  have hq := field_bound hp ho
  have ht := mask_bit hq
  rw [← hh.2, Nat.testBit_or, repeat_bit hp ho, hn, Bool.or_false, bad] at ht
  obtain ⟨i, hi, hi'⟩ := Plane.anyBit_iff.mp ht
  have hi'' := hs i hi
  rw [← hx i hi, ← recovered hp ho] at hi''
  exact Solo.sign_ok hq hi'' hi'

end ConductorDescent.Twin
