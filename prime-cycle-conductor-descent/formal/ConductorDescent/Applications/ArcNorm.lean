module

public import ConductorDescent.Applications.ArcScalar

/-!
# Computing the contrast from the even column

Add a single mark to twice the even column. This changes the
parity difference by a completed inventory, constant inside
each pentagon. All its cross terms cancel between digits in the
same pentagon.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Completed total of the two columns. -/
def completed (F : Row) (d : Digit 5) : ℤ := (stock F d : ℤ) + mark d

/-- Twice the even count with one mark at zero. -/
@[expose]
def lifted (F : Row) (d : Digit 5) : ℤ := 2*(F 0 d : ℤ) + mark d

variable {F : Row} {d e : Digit 5}

theorem lifted_eq (F : Row) (d : Digit 5) :
    lifted F d = excess F d + completed F d := by
  have h : stock F d = F 0 d + F 1 d := by
    rw [stock, Grid.cyclic_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [lifted, excess, completed, h, Nat.cast_add]
  ring

private theorem right (h : Good F) (he : 5*d = 5*e) (a : Digit 5 → ℤ) :
    corr a (completed F) d = corr a (completed F) e := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hh := h.2 (x-d) (x-e) (by rw [mul_sub, mul_sub, he])
  rw [completed, completed, ← Nat.cast_add, ← Nat.cast_add, hh]

private theorem left (h : Good F) (he : 5*d = 5*e) (a : Digit 5 → ℤ) :
    corr (completed F) a d = corr (completed F) a e := by
  rw [corr_reverse, corr_reverse _ _ e]
  exact right h (by rw [mul_neg, mul_neg, he]) a

private theorem expand (F : Row) (d : Digit 5) :
    corr (lifted F) (lifted F) d = corr (excess F) (excess F) d +
      corr (excess F) (completed F) d + corr (completed F) (lifted F) d := by
  rw [corr, corr, corr, corr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [lifted_eq, lifted_eq]; ring

theorem lifted_diff (h : Good F) (he : 5*d = 5*e) :
    corr (lifted F) (lifted F) d - corr (lifted F) (lifted F) e =
      corr (excess F) (excess F) d - corr (excess F) (excess F) e := by
  rw [expand, expand, right h he, left h he]
  ring

end ConductorDescent.Pentagon.Parity
