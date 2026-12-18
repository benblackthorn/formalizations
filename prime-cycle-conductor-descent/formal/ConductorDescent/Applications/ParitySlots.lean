module

public import ConductorDescent.Applications.ShapeWeight
public import ConductorDescent.Applications.SharpColors

/-!
# Signed slots

A slot is specified by a choice of row and a choice of orientation
for a label. For a slot occurring once the parity imbalance is
the sum of the five sign products, one at each color. They are
indexed using the same orientation for every slot.
-/

public section

namespace ConductorDescent

/-- Row and orientation, in that order. -/
abbrev Slot := Bool × Bool

namespace Slot

/-- The selected row. -/
@[expose]
def word (q : Slot) (A B : CyclicTime 24 → ℂ) : CyclicTime 24 → ℂ := if q.1 then A else B

/-- Select the color or its inverse. -/
@[expose]
noncomputable def turn (q : Slot) (z : ℂ) : ℂ := if q.2 then z else z⁻¹

/-- A single ordinary slot has five physical sites. -/
@[expose]
def Single (q : Slot) (A B : CyclicTime 24 → ℂ) (u : ℂ) : Prop :=
  occurrences (fifthWord (q.word A B)) (q.turn u) = 5

/-- The parity product for one color of the chosen slot. -/
@[expose]
noncomputable def sign (q : Slot) (A B : CyclicTime 24 → ℂ) (z : ℂ) : ℤ :=
  parityProduct (q.word A B) (q.turn z)

/-- The imbalance on the label in the chosen row. -/
@[expose]
noncomputable def bias (q : Slot) (A B : CyclicTime 24 → ℂ) (u : ℂ) : ℤ :=
  imbalance (fifthWord (q.word A B)) (q.turn u)

variable {A B : CyclicTime 24 → ℂ} {q : Slot} {u z : ℂ}

theorem row_shape (hs : SharpPair A B) (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (q : Slot) : ColorShape (q.word A B) := by
  apply hs.shape hp
  unfold word
  split <;> simp

theorem involution (q : Slot) (z : ℂ) : q.turn (q.turn z) = z := by
  unfold turn
  split <;> simp

theorem fifth (q : Slot) (z : ℂ) : (q.turn z) ^ 5 = q.turn (z ^ 5) := by
  unfold turn
  split <;> simp

theorem Single.count (hq : q.Single A B u) (hw : ColorShape (q.word A B))
    (hu : u ≠ 1) (hz : z ^ 5 = u) : occurrences (q.word A B) (q.turn z) = 1 := by
  have hn : q.turn u ≠ 1 := by
    unfold turn
    split
    · exact hu
    exact mt inv_eq_one.mp hu
  unfold Single at hq
  rw [hw.nonidentity hn ((fifth q z).trans (congrArg q.turn hz))] at hq
  omega

theorem Single.color_set (hq : q.Single A B u) (hw : ColorShape (q.word A B)) (hu : u ≠ 1) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ^ 5 = u) ∧ S.Nonempty := by
  refine ⟨(colorSet (q.word A B) (q.turn u)).image q.turn, fun x => ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      rw [fifth, (Finset.mem_filter.mp hz).2, involution]
    intro he
    obtain ⟨i, hi⟩ := Finset.card_pos.mp ((hq.count hw hu he).symm ▸ Nat.one_pos :
      0 < occurrences (q.word A B) (q.turn x))
    refine Finset.mem_image.mpr ⟨q.turn x, Finset.mem_filter.mpr ⟨?_, ?_⟩, involution _ _⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mp hi⟩
    rw [fifth, he]
  unfold Single at hq
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < occurrences (fifthWord (q.word A B))
    (q.turn u) by omega)
  exact (colors_nonempty (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mp hi⟩)).image _

theorem Single.sum (hq : q.Single A B u) (hw : ColorShape (q.word A B))
    (hu : u ≠ 1) {S : Finset ℂ} (hS : ∀ z, z ∈ S ↔ z ^ 5 = u) :
    ∑ z ∈ S, q.sign A B z = q.bias A B u := by
  rw [bias, ← color_sum]
  refine Finset.sum_bij' (fun z _ => q.turn z) (fun z _ => q.turn z)
    (fun z hz => ?_) (fun z hz => ?_) (fun _ _ => involution _ _) (fun _ _ => involution _ _)
    (fun z hz => (parity_single (hq.count hw hu ((hS _).mp hz))).1.symm)
  · have he := (hS _).mp hz
    have hc := hq.count hw hu he
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
      0 < occurrences (q.word A B) (q.turn z))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_filter.mp hi⟩,
      (fifth q z).trans (congrArg q.turn he)⟩
  rw [hS, fifth, (Finset.mem_filter.mp hz).2, involution]

end Slot

end ConductorDescent
