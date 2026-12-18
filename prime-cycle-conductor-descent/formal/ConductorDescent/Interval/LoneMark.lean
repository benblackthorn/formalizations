module

public import ConductorDescent.Interval.BalancedSlots
public import ConductorDescent.Interval.FibreCuts

/-!
# A single incidence at a mark forces concentration

At a nonzero absolute label occurring once, the only surviving term
of the first moment is the projected position of that colour in the
corresponding full slot. Hence an entire slot lies over one point.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w l

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {J : Type v} [Fintype J] {E : Type w} [AddCommGroup E]
  {Q : Type l} [AddCommGroup Q]

/-- One signed occurrence at a mark and no other occurrence of
either sign in either row. -/
@[expose]
def LoneMark (a b : J → E) (i : J) : Prop :=
  a i ≠ 0 ∧ (∀ j, a j = a i → j = i) ∧
    (∀ j, a j ≠ -a i) ∧ (∀ j, b j ≠ a i) ∧ (∀ j, b j ≠ -a i)

namespace Slots

variable {A B : Slots p J G} {a b : J → E} {i : J} (π : G →* Multiplicative Q)

omit [Fintype G] in
theorem lone_trace (h : LoneMark a b i) (r s : Ratios p J) :
    A.trace π a (a i) r + B.trace π b (a i) s = project π (A.place i (r (some i) none)) := by
  obtain ⟨_, unique, neg, other, back⟩ := h
  have eq (j : J) : a j = a i ↔ j = i := ⟨unique j, fun e => e ▸ rfl⟩
  simp [trace, missingSum, eq, neg, other, back, sum_filter]

omit [Fintype J] in
theorem aligned_population (pos : 0 < p)
    (constant : ∀ z w, π (A.place i z) = π (A.place i w)) :
    ∃ y, population π (A.sites (some i)) y = p := by
  refine ⟨π (A.place i ⟨1, one_pow p⟩), ?_⟩
  have all (x) (hx : x ∈ A.sites (some i)) :
      π x = π (A.place i ⟨1, one_pow p⟩) := by
    have eq := A.place_unique (z := (A.coord (some x)).2) (A.mem_sites.mp hx) rfl
    exact (congrArg π eq.symm).trans (constant _ _)
  refine Eq.trans (congrArg Finset.card ?_) (show (A.sites (some i)).card = p from ?_)
  · exact filter_true_of_mem all
  simpa using A.card_sites pos (some i)

end Slots

end ConductorDescent.Interval
