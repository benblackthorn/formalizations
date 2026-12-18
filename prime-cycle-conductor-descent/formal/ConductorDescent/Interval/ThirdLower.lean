module

public import ConductorDescent.Interval.ThirdTally

/-!
# Testing all rectangles at every quotient lag

For a fixed displacement every displayed rectangle gives
a lower bound on the same pooled mass.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Test the entire list of displayed source coordinates. -/
@[expose]
def enough (p : Digits.Triple) (x : Row) (h : Fin 3) (d : Fin 7) (M : ℕ) : Bool :=
  let q := layout p
  [0, q.1, q.2.1, q.2.2].all fun i => decide (7 * Nine.minSix (entry p x h d i) ≤ M)

/-- Three displacements and three nonzero magnitudes. -/
@[expose]
def occupied (p : Shape) (x y : Row) : Bool :=
  [1,2,3].all fun d => [0,1,2].all fun h =>
    let M := tally p.1 x h d + tally p.2 y h d
    enough p.1 x h d M && enough p.2 y h d M

variable {A B : Grid} {D E : Strip} {p : Shape}

theorem occupied_read (h : Diagram A B D E p) (v : Valid p.1) (w : Valid p.2) :
    occupied p (read D p.1) (read E p.2) := by
  refine List.all_eq_true.mpr fun d hd => List.all_eq_true.mpr fun t _ => ?_
  have nz : d ≠ 0 := by
    intro e
    exact (by decide : (0 : Fin 7) ∉ [1,2,3]) (e ▸ hd)
  simp only [enough, tally_read h.left v, tally_read h.right w, Bool.and_eq_true,
    List.all_eq_true, entry_read h.left v, entry_read h.right w, decide_eq_true_eq]
  refine ⟨fun i _ => h.lower d nz i _, fun i _ => ?_⟩
  rw [add_comm]
  exact h.other d nz i _

end ConductorDescent.Interval.Third
