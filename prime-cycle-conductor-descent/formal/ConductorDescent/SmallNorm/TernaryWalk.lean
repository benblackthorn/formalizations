module

public import ConductorDescent.SmallNorm.TernaryFive

/-!
# Subdividing a bounded traversal

Each admissible first pair of indices starts an independent check.
The order of these checks is immaterial. The proof only requires
that their lists cover the admissible first pairs.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n : ℕ} {p : Equiv.Perm (Fin 11)} {f : Check}

/-- Allowed first pairs of unanchored indices passing the first reflection bound. -/
@[expose]
def initials (n : ℕ) : List (ℕ × ℕ) :=
  (choices (limits n) 2044).flatMap fun x =>
    ((choices (limits n) (advance 2044 x)).filter (forward (maxima n) x)).map (x, ·)

/-- Check the second reflection bound and remaining choices after one initial pair. -/
@[expose]
def start (n : ℕ) (f : Check) (x y : ℕ) : Bool :=
  let m := limits n
  let r := advance (advance 2044 x) y
  (choices m r).all fun z =>
    let s := advance r z
    (choices m s).all fun t =>
      !(follow (maxima n) x y z t) || fast5 m (advance s t) (f x y z t)

/-- Check all required completions for the supplied list of initial pairs. -/
@[expose]
def run (n : ℕ) (f : Check) (xs : List (ℕ × ℕ)) := xs.all fun a => start n f a.1 a.2

theorem run_append {xs ys : List (ℕ × ℕ)} (a : run n f xs = true) (b : run n f ys = true) :
    run n f (xs ++ ys) = true := by
  rw [run, List.all_append, Bool.and_eq_true]
  exact ⟨a, b⟩

theorem run_applies (hn : n < 60) (h : First n p) (a : p 0 = 0) (b : p 1 = 1)
    (ok : run n f (initials n) = true) :
    f (p 2).val (p 3).val (p 4).val (p 5).val (p 6).val (p 7).val
      (p 8).val (p 9).val (p 10).val = true := by
  have s := initial a b
  have u := s.step 2 rfl
  have v := u.step 3 rfl
  have w := v.step 4 rfl
  have mem : ((p 2).val, (p 3).val) ∈ initials n := by
    refine List.mem_flatMap.mpr ⟨_, s.mem hn h a b 2 rfl (by decide), ?_⟩
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨u.mem hn h a b 3 rfl (by decide), forward_of_first hn h a b⟩, rfl⟩
  have i := List.all_eq_true.mp ok _ mem
  have j := List.all_eq_true.mp i _ (v.mem hn h a b 4 rfl (by decide))
  have k := List.all_eq_true.mp j _ (w.mem hn h a b 5 rfl (by decide))
  simp only [follow_of_first hn h a b, Bool.not_true, Bool.false_or] at k
  exact fast5_ok hn h a b (w.step 5 rfl) k

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
