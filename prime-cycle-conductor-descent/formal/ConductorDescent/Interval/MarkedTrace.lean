module

public import ConductorDescent.Interval.SlotPartners
public import ConductorDescent.Interval.LagMoment

/-!
# The surviving terms in the first moment

A full slot contributes only when the other end is the mark. For
difference d the source term reads the full slot at colour r and the
target term reads it at the inverse colour.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w l

open Finset
open scoped Classical

namespace Slots

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {J : Type v} [Fintype J] {E : Type w} [AddCommGroup E]
  {Q : Type l} [AddCommGroup Q] (π : G →* Multiplicative Q)
  (A : Slots p J G) (a : J → E) (d : E) (r : Ratios p J)

/-- Project the sites whose partners would be the missing marked occurrence. -/
@[expose]
noncomputable def missingSum : Q :=
  ∑ i with a i = d, project π (A.place i (r (some i) none))

/-- The net contribution at the mark in this row. -/
@[expose]
noncomputable def trace : Q :=
  A.missingSum π a d r - A.missingSum π a (-d) (backRatio r)

private theorem missing_eq (hd : d ≠ 0) :
    A.missingSum π a d r = ∑ x with A.missing a d r x, project π x := by
  apply sum_bij (fun i _ => A.place i (r (some i) none))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by simp [missing, slot_place, letter_place,
      (mem_filter.mp hi).2]⟩
  · intro i _ j _ e
    have eq := congrArg A.slot e
    simpa only [slot_place, Option.some.injEq] using eq
  · intro x hx
    have h := (mem_filter.mp hx).2
    obtain ⟨i, hi⟩ : ∃ i, A.slot x = some i := by
      cases h' : A.slot x with
      | none => exact (hd (by simpa [h'] using h.1.symm)).elim
      | some i => exact ⟨i, rfl⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [hi] using h.1⟩,
      A.place_unique hi (by simpa [hi] using h.2)⟩
  · exact fun _ _ => rfl

private noncomputable def complete : Q :=
  ∑ x, (univ.filter (fun j => gap a (A.slot x) j = d)).card • project π x

private theorem outgoing_eq (hp : 0 < p) (hd : d ≠ 0) :
    outgoing π (A.hit a d r) = A.complete π a d - A.missingSum π a d r := by
  rw [eq_sub_iff_add_eq, missing_eq π A a d r hd, sum_filter, outgoing, complete,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← partners A a d r hp, add_smul]
  by_cases h : A.missing a d r x <;> simp [h]

private theorem trace_eq (hp : 0 < p) (hd : d ≠ 0) :
    (∑ t, edgeCount (A.hit a d r) t • project π t) =
      (A.complete π a (-d) - A.complete π a d) + A.trace π a d r := by
  rw [edge_moment, hit_reverse A a d r hp.ne', outgoing_eq π A a _ _ hp (neg_ne_zero.mpr hd),
    outgoing_eq π A a _ _ hp hd, trace]
  abel

/-- Equality of two incidence counts at each lag forces equality of
the pooled contributions at the marks. -/
theorem marked_trace {A B : Slots p J G} {a b : J → E} {d : E}
    {r s v w : Ratios p J} (hp : 0 < p) (hd : d ≠ 0)
    (counts : ∀ t, edgeCount (A.hit a d r) t + edgeCount (B.hit b d s) t =
      edgeCount (A.hit a d v) t + edgeCount (B.hit b d w) t) :
    A.trace π a d r + B.trace π b d s = A.trace π a d v + B.trace π b d w := by
  have all := sum_congr (s₁ := univ) rfl
    (fun t _ => congrArg (· • project π t) (counts t))
  simp only [add_smul, sum_add_distrib, trace_eq π _ _ d _ hp hd] at all
  rw [add_add_add_comm, add_add_add_comm (A.complete π a (-d) - _)
    (A.trace π a d v)] at all
  exact add_left_cancel all

end Slots

end ConductorDescent.Interval
