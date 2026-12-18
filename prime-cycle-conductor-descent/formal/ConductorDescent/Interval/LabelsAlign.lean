module

import ConductorDescent.Interval.LabelsBin
public import ConductorDescent.Interval.LabelsRatios
public import ConductorDescent.Interval.LoneMark

/-!
# Concentration from a unique marked incidence

Fix the power class of the product between a full slot and the mark.
Its multiplicities at two colours give equal projected first moments.
When that slot has the only incidence at a mark, its colours therefore
all project to one position.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

universe w

variable {k p j : ℕ} {G : Type u} [Group G] [Fintype G]
  {W V : G → ℂ} {J : Type v} (A : Marked k p J W) (B : Marked k p J V)
  {d : Label k} {c : ℂ}

private theorem both_counts (l : IsRow k W) (r : IsRow k V)
    (hd : d ≠ 0) (hm : c ^ p = value d) (z : Phase p) (t : G) :
    edgeCount (A.slots.hit A.code d (ratio A hm z)) t +
      edgeCount (B.slots.hit B.code d (ratio B hm z)) t =
        (univ.filter fun i => correctedList W V t i = c * z.val).card := by
  have miss : 1 ≠ c * z.val := by
    intro e
    apply hd
    apply value_injective
    rw [value_zero, ← hm]
    have eq := congrArg (fun v => v ^ p) e.symm
    rwa [mul_pow, z.2, mul_one, one_pow] at eq
  rw [edgeCount, edgeCount, card_filter, card_filter, card_filter, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, miss, ↓reduceIte, zero_add]
  congr 1 <;> apply sum_congr rfl <;> intro x _
  · simp only [hit_iff A l hm z]
    rfl
  simp only [hit_iff B r hm z]
  rfl

variable [Fintype J]

theorem aligned {Q : Type w} [AddCommGroup Q] (π : G →* Multiplicative Q)
    (hp : 0 < p) (l : IsRow k W) (r : IsRow k V)
    (cycles : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    {i : J} (h : LoneMark A.code B.code i) (z w : Phase p) :
    π (A.slots.place i z) = π (A.slots.place i w) := by
  have hm : A.turn (some i) ^ p = value (A.code i) := (A.at_slot (some i)).symm
  apply Multiplicative.toAdd.injective
  change project π (A.slots.place i z) = project π (A.slots.place i w)
  rw [← at_mark A i hm z, ← at_mark A i hm w]
  rw [← Slots.lone_trace (A := A.slots) (B := B.slots) π h (ratio A hm z) (ratio B hm z),
    ← Slots.lone_trace (A := A.slots) (B := B.slots) π h (ratio A hm w) (ratio B hm w)]
  apply Slots.marked_trace π hp h.1
  intro t
  by_cases ht : t = 1
  · simp [ht, edgeCount, Slots.hit, gap, h.1.symm]
  rw [both_counts A B l r h.1 hm, both_counts A B l r h.1 hm]
  exact same_count hp (cycles t ht) (by rw [mul_pow, mul_pow, z.2, w.2])

end ConductorDescent.Interval.Labels
