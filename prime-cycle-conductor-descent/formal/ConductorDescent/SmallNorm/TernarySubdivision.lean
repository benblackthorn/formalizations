module

public import ConductorDescent.SmallNorm.TernaryTables

/-!
# Smaller checks within one pair of initial indices

Some choices of the first two indices still leave all seven
remaining occurrences in arbitrary order. Split those checks
one position later. The same Boolean condition is used on
every part of a list.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n x y : ℕ} {f : Check} {u v : List ℕ}

/-- Admissible third unanchored indices after the given first pair. -/
@[expose]
def thirds (n x y : ℕ) := choices (limits n) (advance (advance 2044 x) y)

/-- Test all required completions for the supplied list of third indices. -/
@[expose]
def part (n : ℕ) (f : Check) (x y : ℕ) (zs : List ℕ) :=
  let m := limits n
  let r := advance (advance 2044 x) y
  zs.all fun z =>
    let s := advance r z
    (choices m s).all fun t =>
      !(follow (maxima n) x y z t) || fast5 m (advance s t) (f x y z t)

theorem part_append (a : part n f x y u = true) (b : part n f x y v = true) :
    part n f x y (u ++ v) = true := by
  simp only [part, List.all_append, Bool.and_eq_true] at *
  exact ⟨a, b⟩

theorem run_of_eq {xs : List (ℕ × ℕ)} (e : initials n = xs) (a : run n f xs = true) :
    run n f (initials n) = true := e.symm ▸ a

theorem part_of_eq (e : thirds n x y = u) (a : part n f x y u = true) :
    part n f x y (thirds n x y) = true := e.symm ▸ a

theorem run_single (a : part n f x y (thirds n x y) = true) : run n f [(x, y)] = true := by
  simp only [run, List.all_cons, List.all_nil, Bool.and_true]
  exact a

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
