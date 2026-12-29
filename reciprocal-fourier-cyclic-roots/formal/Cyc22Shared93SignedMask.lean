module

public import Cyc22Shared93ShortClaim
public import Cyc22Shared93Affine

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

open Orbit

/-- This is a description on all 22 literal labels. -/
@[expose] def presents (L : Shore) (l : Bool) (X Y : Finset Key) : Prop :=
  ∀ b t, label (bitAt l b) t ∈ L ↔ t ∈ layer X Y b

theorem presents.zero {L : Shore} {l : Bool} {X Y : Finset Key}
    (h : presents L l X Y) (t : Key) : label l t ∈ L ↔ t ∈ X := by
  have r := h false t
  rwa [show bitAt l false = l by cases l <;> rfl] at r

theorem presents.one {L : Shore} {l : Bool} {X Y : Finset Key}
    (h : presents L l X Y) (t : Key) : label (!l) t ∈ L ↔ t ∈ Y := by
  have r := h true t
  rwa [show bitAt l true = !l by cases l <;> rfl] at r

theorem present_image (l : Bool) (X Y : Finset Key) :
    presents (X.image (label l) ∪ Y.image (label (!l))) l X Y := by
  intro b t
  cases l <;> cases b <;> simp [bitAt,layer,Finset.mem_image,same_label]

theorem present_unique {L U : Shore} {l : Bool} {X Y : Finset Key}
    (lo : presents L l X Y) (hi : presents U l X Y) : L = U := by
  apply Finset.ext
  intro i
  obtain ⟨b,t,rfl⟩ := address_cases i
  have back : bitAt l (bitAt l b) = b := by cases l <;> cases b <;> rfl
  have e := (lo (bitAt l b) t).trans (hi (bitAt l b) t).symm
  rwa [back] at e

private theorem add_layer (l : Bool) (X : Finset Key) (H : Shore)
    (separate : ∀ x, label l x ∉ H) (f : Site → ℂ) :
    (X.image (label l) ∪ H).card = X.card + H.card ∧
    (∑ i ∈ X.image (label l) ∪ H, f i) = (∑ x ∈ X, f (label l x)) + ∑ i ∈ H, f i := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have fresh : label l p ∉ X.image (label l) ∪ H := by
      intro h
      rcases Finset.mem_union.mp h with hi|hi
      · obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hi
        exact hp (((same_label _ _ _ _).mp he).2 ▸ ht)
      · exact separate p hi
    have step : (insert p X).image (label l) ∪ H =
        insert (label l p) (X.image (label l) ∪ H) := by
      apply Finset.ext
      intro i
      simp
    rw [step, Finset.card_insert_of_notMem hp, Finset.card_insert_of_notMem fresh,
      Finset.sum_insert hp, Finset.sum_insert fresh, ih.1, ih.2]
    exact ⟨by omega, (add_assoc _ _ _).symm⟩

theorem presents.split {L : Shore} {l : Bool} {X Y : Finset Key}
    (h : presents L l X Y) (f : Site → ℂ) : L.card = X.card + Y.card ∧
    (∑ i ∈ L, f i) = (∑ x ∈ X, f (label l x)) + ∑ y ∈ Y, f (label (!l) y) := by
  have sep (x : Key) : label l x ∉ Y.image (label (!l)) := by
    intro e
    obtain ⟨_,_,bad⟩ := Finset.mem_image.mp e
    have impossible := ((same_label _ _ _ _).mp bad).1
    cases l <;> contradiction
  have col := add_layer (!l) Y ∅ (by simp) f
  simp only [Finset.union_empty, Finset.card_empty,
    Finset.sum_empty, add_zero] at col
  rw [present_unique h (present_image l X Y)]
  have full := add_layer l X (Y.image (label (!l))) sep f
  rw [col.1,col.2] at full
  exact full

end Cyc22.Shared93.Dual
