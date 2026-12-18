module

public import ConductorDescent.Interval.FibreCuts

/-!
# Counting differences above a quotient lag

Apply the same calculation to the full exponents and to
their grades. The expression on the quotient sees only a
table of populations.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {H : Type v}
  {E : Type} [AddCommGroup E] [DecidableEq E]

/-- All positions carrying one specified entry. -/
@[expose]
def sites (a : G → E) (j : E) : Finset G := univ.filter (fun x => a x = j)

variable [Group G] [Group H] [Fintype H]

/-- The column indexed by a single difference. -/
@[expose]
def column (a : G → E) (t : G) (d : E) : ℕ :=
  ∑ x, if a x - a (x * t) = d then 1 else 0

/-- Populations of the entries over all quotient points. -/
@[expose]
noncomputable def table (π : G →* H) (a : G → E) (y : H) (j : E) : ℕ :=
  population π (sites a j) y

/-- Products of the two populations in each ordered rectangle. -/
@[expose]
def mass [Fintype E] (A : H → E → ℕ) (h : H) (d : E) : ℕ :=
  ∑ j, ∑ y, A y j * A (y * h) (j - d)

omit [AddCommGroup E] in
theorem table_total (π : G →* H) (a : G → E) (j : E) :
    (∑ y, table π a y j) = (sites a j).card := sum_population π _

omit [AddCommGroup E] [Fintype H] in
theorem table_size [Fintype E] (π : G →* H) (a : G → E) (y : H) :
    (∑ j, table π a y j) = population π univ y := by
  have eq (j : E) : table π a y j =
      ((univ.filter fun x => π x = y).filter fun x => a x = j).card :=
    congrArg card (by ext; simp [sites, and_comm])
  simp only [eq]
  simpa only [population, sum_const, smul_eq_mul, mul_one, Nat.cast_id] using
    sum_fiberwise (univ.filter fun x => π x = y) a (fun _ => (1 : ℕ))

theorem column_cuts [Fintype E] (a : G → E) (t : G) (d : E) :
    column a t d = ∑ j, cuts (sites a j) (sites a (j - d)) t := by
  rw [column, ← sum_fiberwise univ a]
  refine sum_congr rfl fun j _ => ?_
  rw [cuts_from]
  refine sum_congr rfl fun x hx => ?_
  simp only [sites, mem_filter, mem_univ, true_and, (mem_filter.mp hx).2,
    sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm d, eq_comm (a := j)]

theorem fibre_mass [Fintype E] (π : G →* H) (a : G → E) (h : H) (d : E) :
    (∑ t with π t = h, column a t d) = mass (table π a) h d := by
  simp only [column_cuts]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => fibre_cuts π _ _ _

end ConductorDescent.Interval.Digits
