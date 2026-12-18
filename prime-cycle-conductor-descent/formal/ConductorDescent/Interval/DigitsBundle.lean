module

public import ConductorDescent.Interval.NineNoMarked
import ConductorDescent.Interval.NineNoDouble

/-!
# Short sums of incidence counts

Track the number of rectangles and the number of marked
rectangles. Sums longer than two need no witnesses here.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G]

/-- A single rectangle, with its mark count. -/
@[expose]
def UnitRect (f : G → ℕ) (m : ℕ) : Prop :=
  ∃ S T : Finset G, f = cuts S T ∧
    ((m = 0 ∧ S.card = 7 ∧ T.card = 7) ∨ (m = 1 ∧ Nine.Punctured S T))

/-- Decomposition data only at total length zero, one, or two. -/
structure Bundle (f : G → ℕ) (n m : ℕ) : Prop where
  empty : n = 0 → m = 0 ∧ f = 0
  one : n = 1 → UnitRect f m
  two : n = 2 → ∃ g h i j, f = g + h ∧ m = i + j ∧ UnitRect g i ∧ UnitRect h j

variable {f g : G → ℕ} {n m x y : ℕ}

theorem Bundle.add (left : Bundle f n x) (right : Bundle g m y) :
    Bundle (f + g) (n + m) (x + y) := by
  by_cases a : n = 0
  · obtain ⟨u, v⟩ := left.empty a
    simpa only [a, u, v, zero_add] using! right
  by_cases b : m = 0
  · obtain ⟨u, v⟩ := right.empty b
    simpa only [b, u, v, add_zero] using! left
  refine ⟨fun h => by omega, fun h => by omega, fun h => ?_⟩
  exact ⟨f, g, x, y, rfl, rfl, left.one (by omega), right.one (by omega)⟩

theorem Bundle.sum {I : Type v} [Fintype I] {F : I → G → ℕ} {a b : I → ℕ}
    (h : ∀ i, Bundle (F i) (a i) (b i)) :
    Bundle (∑ i, F i) (∑ i, a i) (∑ i, b i) := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun e => by omega, fun e => by omega⟩
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (h i).add ih

variable [Fintype G]

private theorem reject (size : Fintype.card G = 27) (l : UnitRect f x) (r : UnitRect g y)
    (same : x + y ≠ 1) (dv : ∀ t, 7 ∣ f t + g t) : False := by
  obtain ⟨S, T, rfl, a⟩ := l
  obtain ⟨U, V, rfl, b⟩ := r
  rcases a with ⟨a, s, t⟩ | ⟨a, p⟩ <;> rcases b with ⟨b, u, v⟩ | ⟨b, q⟩
  · exact Nine.no_two size s t u v dv
  · omega
  · omega
  exact Nine.no_marked size p q dv

theorem Bundle.long (size : Fintype.card G = 27) (h : Bundle f n m)
    (marks : m ≠ 1) (dv : ∀ t, 7 ∣ f t) : n = 0 ∨ 3 ≤ n := by
  by_contra! bad
  rcases show n = 1 ∨ n = 2 by omega with one | two
  · exact reject size (h.one one) (h.one one) (by omega) (fun t => dvd_add (dv t) (dv t))
  obtain ⟨a, b, i, j, rfl, rfl, ha, hb⟩ := h.two two
  exact reject size ha hb marks dv

end ConductorDescent.Interval.Digits
