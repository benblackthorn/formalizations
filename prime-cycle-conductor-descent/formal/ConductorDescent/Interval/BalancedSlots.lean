module

public import ConductorDescent.Interval.MarkedTrace
import ConductorDescent.Interval.Coefficients
import ConductorDescent.Boundary.Roots

/-!
# Divisibility and colour balance for integral rephasings

Each nonzero height difference has equally many occurrences of each
ratio at a fixed lag. Use the first moment to convert this into a
relation among just the slots meeting the marks.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w

open Finset
open scoped Classical

namespace Slots

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {J : Type v} {A B : Slots p J G} {a b : J → ℤ}

private theorem total_terms (A B : Slots p J G) (a b : J → ℤ) {d : ℤ}
    (hd : d ≠ 0) (t : G) :
    (univ.filter (fun i => heightDifference (A.lift a, B.lift b) t i = d)).card =
      A.terms a d t + B.terms b d t := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  rw [terms, terms, card_filter, card_filter]
  simp [heightDifference, lift, gap, hd.symm, -sum_boole]
  congr 1 <;> apply sum_congr rfl <;> intro x _ <;> congr 1

theorem divisible (pp : p.Prime)
    (pres : PreservesPooledLags (A.letter, B.letter) (A.lift a, B.lift b)) :
    Divisible A B a b := by
  intro d hd t
  by_cases ht : t = 1
  · simp [ht, terms, gap, hd.symm]
  rw [← total_terms A B a b hd]
  exact selected_lag_dvd pp A.alphabet B.alphabet pres ht (· = d) hd.symm

private theorem height_terms (A B : Slots p J G) (a b : J → ℤ) {d : ℤ}
    (hp : p ≠ 0) (hd : d ≠ 0) (t : G) (z : Phase p) :
    heightCount (A.letter, B.letter) (A.lift a, B.lift b) t d z.val =
      edgeCount (A.hit a d (fun _ _ => z)) t + edgeCount (B.hit b d (fun _ _ => z)) t := by
  have test (C : Slots p J G) (x y : G) :
      C.letter x * (starRingEnd ℂ) (C.letter y) = z.val ↔ C.letter x = z.val * C.letter y := by
    change C.letter x * star (C.letter y) = _ ↔ _
    rw [star_eq_inv hp (C.alphabet y), ← div_eq_mul_inv,
      div_eq_iff (letter_ne_zero hp (C.alphabet y))]
  rw [heightCount, card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  rw [edgeCount, edgeCount, card_filter, card_filter]
  simp [heightDifference, lift, correctedList, completedRow, hd.symm, hit, gap, -sum_boole]
  simp only [test]
  congr 1 <;> apply sum_congr rfl <;> intro x _ <;> congr 1

/-- The total projected contribution at both marks does not depend
on the chosen colour. -/
theorem balanced [Fintype J] (pp : p.Prime)
    (pres : PreservesPooledLags (A.letter, B.letter) (A.lift a, B.lift b))
    {Q : Type w} [AddCommGroup Q] (π : G →* Multiplicative Q)
    {d : ℤ} (hd : d ≠ 0) (z w : Phase p) :
    A.trace π a d (fun _ _ => z) + B.trace π b d (fun _ _ => z) =
      A.trace π a d (fun _ _ => w) + B.trace π b d (fun _ _ => w) := by
  apply marked_trace π pp.pos hd
  intro t
  rw [← height_terms A B a b pp.ne_zero hd, ← height_terms A B a b pp.ne_zero hd]
  by_cases ht : t = 1
  · simp [ht, heightCount, heightDifference, hd.symm, Fintype.sum_sum_type,
      Fintype.sum_option, card_filter, -sum_boole]
  exact equal_nonzero pp A.alphabet B.alphabet pres ht hd z z.2 w w.2

end Slots

end ConductorDescent.Interval
