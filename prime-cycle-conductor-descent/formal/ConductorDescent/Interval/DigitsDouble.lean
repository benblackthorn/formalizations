module

public import ConductorDescent.Interval.DigitsFirst
import ConductorDescent.Interval.DigitsPoint
public import ConductorDescent.Interval.DigitsFrame
import ConductorDescent.Interval.DifferenceSet
import ConductorDescent.Interval.NineQuotients

/-!
# A doubled grade cannot be an isolated binary mask

The pooled first moment forces the sum of each pair of
positions to be the same. This reflects the selected row
in the quotient of order three.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ} {d : Fin 7}

private theorem reflected {π : G →* Nine.Three} {j : Fin 49} (sz : (sites a j).card = 2)
    {c : Fin 3} (eq : moment a (fun x => (π x).toAdd) j = c) (y : Nine.Three) :
    table π a y j = table π a (Multiplicative.ofAdd c / y) j := by
  obtain ⟨u, v, ne, pair⟩ := card_eq_two.mp sz
  have add : π u * π v = Multiplicative.ofAdd c := by
    rw [moment, ← sum_filter] at eq
    change ∑ x ∈ sites a j, (π x).toAdd = c at eq
    rw [pair, sum_pair ne] at eq
    exact Multiplicative.toAdd.injective eq
  have iff (z w : Nine.Three) (h : z * w = Multiplicative.ofAdd c) :
      z = Multiplicative.ofAdd c / y ↔ w = y := by
    rw [← h, eq_div_iff_mul_eq', mul_left_cancel_iff, eq_comm]
  simp only [table, population, pair, card_filter, sum_pair ne,
    iff _ _ add, iff _ _ ((mul_comm _ _).trans add), add_comm]

theorem Admissible.no_double (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (ne : d ≠ 0) (two : m d = 2) (none : m (-d) = 0) (other : r d + r (-d) = 0)
    (dv : ∀ t, 7 ∣ cross (sites (grade ∘ a) d) t) : False := by
  obtain ⟨π, onto⟩ := Nine.third n
  let p : G → Fin 3 := fun x => (π x).toAdd
  let c := first a b p (join d 0)
  have sz := left.grades d
  rw [ite_eq_right ne, add_zero, two] at sz
  apply no_reflection (by decide) n sz dv onto (Multiplicative.ofAdd c)
  intro y
  change table π (grade ∘ a) y d = table π (grade ∘ a) _ d
  rw [(left.frame n onto).fold, (left.frame n onto).fold]
  refine sum_congr rfl fun i _ => ?_
  have same := h.first_moment π ((grade_join d i).trans (grade_join d 0).symm)
  change first a b p (join d i) = c at same
  have neg := (grade_neg _).trans (congrArg Neg.neg (grade_join d i))
  rw [first, left.none p (j := -join d i) (by rw [neg, none]),
    right.none p (j := join d i) (by rw [grade_join]; omega),
    right.none p (j := -join d i) (by rw [neg]; omega), sub_zero, sub_zero, add_zero] at same
  apply reflected _ same
  have eq := left.row (join d i)
  have nz : join d i ≠ 0 := fun e => ne ((grade_join d i).symm.trans (e ▸ rfl))
  rwa [grade_join, two, ite_eq_right nz, add_zero] at eq

end ConductorDescent.Interval.Digits
