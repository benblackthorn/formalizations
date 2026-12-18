module

public import ConductorDescent.Interval.PrismCodes

/-!
# The surviving pairs of masks

The first nontrivial frequency of either unknown word
has a prescribed multiple of its power. Test that condition
before comparing its direct value with the other row.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Fill the vacant places after a word of size fourteen. -/
@[expose]
def complement (x : Nine.Triple) : Nine.Triple :=
  (9-x.1,9-x.2.1,9-x.2.2)

/-- An ordered pair of grade words. -/
abbrev Row := List Nine.Triple × List Nine.Triple

/-- Two rows on the small quotient. -/
abbrev Table := Row × Row

/-- Unmarked rows specified by the index and the mask pair. -/
@[expose]
def odd (j : Fin 16) (p : ℕ × ℕ) : Row :=
  (unmarked (canonical j) p.1, unmarked (-canonical j) p.2)

/-- Direct and reverse values at the first nonzero colour frequency. -/
@[expose]
def first (w : List Nine.Triple) := evaluate 1 colours w

/-- Marked words which satisfy the transferred power equation. -/
@[expose]
def available (x y : List Nine.Triple) : List (List Nine.Triple) :=
  let z := weights (first x) (first y)
  (words (complement (total x)) (marks 2)).filter fun w =>
    decide (z.1 * power (first w) = z.2)

/-- Form complete tables satisfying the cross product equation. -/
@[expose]
def pairings (p : Row) (l r : List (List Nine.Triple)) : List Table :=
  let a := first p.1
  let b := first p.2
  l.flatMap fun w => (r.filter fun v =>
    decide ((first w).1*a.2 + (first v).1*b.2 = 0)).map fun v => ((w,p.1),(v,p.2))

/-- Keep the tables that satisfy both power tests and the cross equation. -/
@[expose]
def matchesFor (p : Row) : List Table :=
  pairings p (available p.1 p.2) (available p.2 p.1)

variable {A B : Grid} {D E : Strip}

theorem first_line (A : Grid) (i : Fin 7) : first (line A i) = entry A i 1 :=
  congrFun (evaluate_eq A i) 1

private theorem available_line (a : Frame 9 (counts (0,1,1) 1) A D)
    (e : let z := weights (entry A 1 1) (entry B 1 1)
      z.1 * power (entry A 0 1) = z.2) :
    line A 0 ∈ available (line A 1) (line B 1) := by
  have t : complement (total (line A 1)) = total (line A 0) := by
    rw [total_line a,total_line a]
    have u := together a sparse 1
    have v := together a sparse (.ofAdd 1)
    have w := together a sparse (.ofAdd 2)
    simp only [complement,triple,mul_one,Prod.mk.injEq]
    omega
  unfold available
  rw [List.mem_filter]
  constructor
  · rw [t,total_line a]
    exact marked_mem a (n := 2) rfl (by decide)
  simp only [first_line,decide_eq_true_eq]
  exact e

theorem matches_lines (h : Diagram A B D E equal) :
    ((line A 0,line A 1),(line B 0,line B 1)) ∈ matchesFor (line A 1,line B 1) := by
  have u := weights_eq h sparse sparse 1 1 (.inr rfl) (by decide)
  obtain ⟨_,l,s⟩ := linked h sparse sparse 1 (by decide)
  have v : let z := weights (entry B 1 1) (entry A 1 1)
      z.1 * power (entry B 0 1) = z.2 := by
    change (power (entry A 1 1) + power (entry B 1 1)) * power (entry A 0 1) =
      (56 - (power (entry A 1 1) + power (entry B 1 1))) * power (entry B 1 1) at u
    simp only [weights,add_comm (power (entry B 1 1)),← s,add_sub_cancel_right] at u ⊢
    linear_combination -u
  refine List.mem_flatMap.mpr ⟨_,available_line h.left u,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨available_line h.right v,?_⟩,rfl⟩⟩
  simp only [first_line,decide_eq_true_eq]
  exact l

end ConductorDescent.Interval.Prism
