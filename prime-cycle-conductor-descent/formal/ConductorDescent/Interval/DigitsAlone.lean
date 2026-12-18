module

public import ConductorDescent.Interval.DigitsPoint
import ConductorDescent.Interval.NineQuotients

/-!
# A nonzero magnitude needs two marked incidences

If there is just one such incidence, the first moment puts
all seven positions above one point of the quotient of order
nine. The fibre has size three.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ} {d : Fin 7} {Q : Type v} [AddCommGroup Q] {p : G → Q}

/-- Equality of the differences of moments within every grade. -/
def Constant (a b : G → Fin 49) (p : G → Q) : Prop :=
  ∀ {j k}, grade j = grade k → first a b p j = first a b p k

theorem Constant.swap (h : Constant a b p) : Constant b a p := by
  intro j k eq
  have step (i) : first b a p i = first a b p i := add_comm _ _
  rw [step, step, h eq]

private theorem only (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (one : m d = 1) (ne : d ≠ 0) (none : m (-d) = 0) (other : r d + r (-d) = 0)
    {x : G} (hx : grade (a x) = d) :
    first a b p (a x) = p x := by
  have e : grade (-a x) = -d := (grade_neg _).trans (congrArg Neg.neg hx)
  have u : r d = 0 := by omega
  have v : r (-d) = 0 := by omega
  rw [first, left.position p one ne hx,
    left.none p (j := -a x) (by rw [e, none]),
    right.none p (j := a x) (by rw [hx, u]),
    right.none p (j := -a x) (by rw [e, v]), sub_zero, sub_zero, add_zero]

variable [Group G]

private theorem alone (n : Fintype.card G = 27)
    [Fintype Q] {π : G →* Multiplicative Q} (onto : Function.Surjective π)
    (size : Fintype.card Q = 9) (h : Constant a b (fun x => (π x).toAdd))
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (one : m d = 1) (ne : d ≠ 0) (none : m (-d) = 0) (other : r d + r (-d) = 0) :
    False := by
  have width := left.grades d
  rw [one, ite_eq_right ne, add_zero, one_mul] at width
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (sites (grade ∘ a) d).card by omega)
  have e : grade (a x) = d := (mem_filter.mp hx).2
  have sub : sites (grade ∘ a) d ⊆ univ.filter (fun y => π y = π x) := by
    intro y hy
    have g : grade (a y) = d := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have same := h (g.trans e.symm)
    rw [only left right one ne none other g, only left right one ne none other e] at same
    exact Multiplicative.toAdd.injective same
  have bound : (sites (grade ∘ a) d).card ≤ population π univ (π x) := card_le_card sub
  rw [population_equal onto] at bound
  have order := card_quotient onto
  rw [Fintype.card_multiplicative, size] at order
  omega

theorem Admissible.marked (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r) (ne : d ≠ 0) :
    m d + m (-d) + r d + r (-d) ≠ 1 := by
  obtain ⟨Q, _, _, π, onto, size⟩ := Nine.quotient n
  have c : Constant a b (fun x => (π x).toAdd) := fun e => h.first_moment π e
  have neg : -d ≠ 0 := neg_ne_zero.mpr ne
  intro e
  rcases show m d = 1 ∨ m (-d) = 1 ∨ r d = 1 ∨ r (-d) = 1 by omega with u | u | u | u
  · exact alone n onto size c left right u ne (by omega) (by omega)
  · exact alone n onto size c left right u neg (by rw [neg_neg]; omega) (by rw [neg_neg]; omega)
  · exact alone n onto size c.swap right left u ne (by omega) (by omega)
  exact alone n onto size c.swap right left u neg (by rw [neg_neg]; omega) (by rw [neg_neg]; omega)

end ConductorDescent.Interval.Digits
