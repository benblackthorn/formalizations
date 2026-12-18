module

public import ConductorDescent.Interval.ThirdTally

/-!
# An upper bound for rows with four distinct grades

The twelve populations of either row have sum 27. The
inequality n² + 6 ≥ 5n on integers bounds each sum of
squares below by 63, leaving at most 87 for the other row.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

variable {A B : Grid} {D E : Strip} {p : Digits.Triple}

/-- All eight slots are in single-slot grades in their respective rows. -/
@[expose]
def simple (p : Shape) : Bool :=
  decide (∀ i, counts p.1 1 i ≤ 1) && decide (∀ i, counts p.2 1 i ≤ 1)

private theorem four_low {a b c d : ℕ} (h : a + b + c + d = 9) :
    21 ≤ a*a + b*b + c*c + d*d := by
  have step (k : ℕ) : 5 * k ≤ k*k + 6 := by
    rcases le_or_gt k 2 with e | e
    · nlinarith [Nat.mul_self_le_mul_self e]
    nlinarith
  have := step a
  have := step b
  have := step c
  have := step d
  omega

theorem energy_low (a : Frame 9 (counts p 1) A D) (v : Valid p) :
    63 ≤ energy (read D p) := by
  have x := four_low (four a v 1)
  have y := four_low (four a v (Multiplicative.ofAdd 1))
  have z := four_low (four a v (Multiplicative.ofAdd 2))
  simp only [energy, square, read, triple, mul_one]
  omega

theorem energy_both {p : Shape} (h : Diagram A B D E p) (v : Valid p.1)
    (w : Valid p.2) (s : simple p) :
    energy (read D p.1) + energy (read E p.2) = 150 := by
  simp only [simple, Bool.and_eq_true, decide_eq_true_eq] at s
  rw [energy_read h.left v, energy_read h.right w, h.energy s.1 s.2]

end ConductorDescent.Interval.Third
