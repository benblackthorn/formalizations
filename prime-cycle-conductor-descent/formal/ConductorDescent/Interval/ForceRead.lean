module

public import ConductorDescent.Interval.ForcePair
public import ConductorDescent.Interval.BandLimit

/-!
# Bounds in terms of the four-column profile

For each difference and each source grade, sum the three endpoint
minima in each row. For each missing pair test every displayed source
and target.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- Sum of endpoint minima at one difference in one row. -/
@[expose]
def ceiling (p : Digits.Triple) (x : Row) (d : Fin 7) : ℕ :=
  total fun i => Band.limit false (select p x i) (Nine.shift (select p x (i-d)))

/-- Opposite populations at each source or target when both differences are missing. -/
@[expose]
def safe (p : Digits.Triple) (x : Row) (d e : Fin 7) : Bool :=
  let a := select p x
  let b := fun j => Nine.shift (a j)
  let q := layout p
  [0,q.1,q.2.1,q.2.2].all fun i =>
    decide ((Nine.column (a i) (combine (b (i-d)) (b (i-e)))).2.2 ≤ 9) &&
    decide ((Nine.column (combine (a (i+d)) (a (i+e))) (b i)).2.2 ≤ 9)

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three} {t : G}
  {p : Digits.Triple} {f : G → Fin 7} {A : Grid} {d e : Fin 7}

theorem ceiling_read (a : Frame 9 (counts p 1) A (table π f)) (v : Valid p)
    (pos : π t = Multiplicative.ofAdd 1) (d : Fin 7) :
    column f t d ≤ ceiling p (read (table π f) p) d := by
  have table_eq (i : Fin 7) :
    triple (table π f) i 1 = Nine.table π (sites f i) 0 := by rfl
  have shift_eq (i : Fin 7) :
    Nine.shift (Nine.table π (sites f i) 0) = Nine.table π (sites f i) 1 := by rfl
  simp only [ceiling, total_eq, select_read a v, table_eq, shift_eq, column_cuts]
  refine sum_le_sum fun i _ => ?_
  exact Band.bound (S := sites f i) (T := sites f (i-d)) (drop := false)
    (fun h => False.elim (Bool.false_ne_true h)) pos

theorem safe_read (a : Frame 9 (counts p 1) A (table π f)) (v : Valid p)
    (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (pos : π t = Multiplicative.ofAdd 1) (ne : d ≠ e)
    (hd : column f t d = 0) (he : column f t e = 0) :
    safe p (read (table π f) p) d e = true := by
  have table_eq (i : Fin 7) :
    triple (table π f) i 1 = Nine.table π (sites f i) 0 := by rfl
  have shift_eq (i : Fin 7) :
    Nine.shift (Nine.table π (sites f i) 0) = Nine.table π (sites f i) 1 := by rfl
  simp only [safe, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, select_read a v,
    table_eq, shift_eq]
  exact fun i _ => ⟨source n onto pos ne hd he i, target n onto pos ne hd he i⟩

end ConductorDescent.Interval.Force
