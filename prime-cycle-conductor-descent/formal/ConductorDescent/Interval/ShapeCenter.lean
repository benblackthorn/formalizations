module

public import ConductorDescent.Interval.ShapeRescale

/-!
# Centered differences as a sufficient finite test

For a proposed multiplier reduce the three labels to the centered
interval. Test the diameter of each row, including the mark.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q i j c : ℕ} {x : Label k} {w : Layout}

/-- Both rows have width below half the prime for this multiplier. -/
@[expose]
def inside (w : Layout) (q i j c : ℕ) : Bool :=
  let a := centered q c
  let b := centered q (c * i)
  let d := centered q (c * j)
  decide (2 * width (w.first a b d) < (q : ℤ)) &&
    decide (2 * width (w.second a b d) < (q : ℤ))

/-- A sufficient arithmetic test for lifting. -/
@[expose]
def windowTest (w : Layout) (q i j : ℕ) : Bool :=
  (List.range (q / 2)).any fun t => inside w q i j (t + 1)

private theorem match_scalar (ord : addOrderOf x = q) (w : Layout) (i j c : ℕ) :
    let v := pair (w.first (centered q c) (centered q (c * i)) (centered q (c * j)))
      (w.second (centered q c) (centered q (c * i)) (centered q (c * j)))
    let f := pair (w.first x ((i : ℤ) • x) ((j : ℤ) • x))
      (w.second x ((i : ℤ) • x) ((j : ℤ) • x))
    ∀ t, v t • x = (c : ℤ) • f t := by
  intro v f t
  have z (n) : centered q (c * n) • x = (c : ℤ) • (n : ℤ) • x := by
    rw [centered_smul ord, Int.natCast_mul, mul_zsmul]
  rcases t with t | t <;>
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;>
    rcases w with (_ | _) | (_ | (_ | _)) <;>
    simp [v, f, pair, Layout.first, Layout.second, z, centered_smul ord]

theorem outside_window (qp : q.Prime) (ord : addOrderOf x = q) (lift : ∃ u, p • u = x)
    (h : Failure p q (w.first x ((i : ℤ) • x) ((j : ℤ) • x))
      (w.second x ((i : ℤ) • x) ((j : ℤ) • x))) : ¬ windowTest w q i j := by
  intro pass
  obtain ⟨t, ht, ok⟩ := List.any_eq_true.mp pass
  rw [List.mem_range] at ht
  have := qp.two_le
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact h.bad (rescale qp ord lift h.killed (c := t + 1) (by omega) (by omega)
    (narrow _ _ ok.1 ok.2)
    (match_scalar ord w i j _))

end ConductorDescent.Interval.Shape
