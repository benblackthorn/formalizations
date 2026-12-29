module

public import Cyc22NativeSquareVocabulary
public import Mathlib.Data.Finset.Card

public section

open scoped BigOperators Classical

namespace Cyc22.Rect

namespace Grading

namespace Over

open Cyc22.Shared93 Cyc22.Shared93.Dual Cyc22.Shared93.Orbit Cyc22.GapThree
open Cyc22.GapTwo.LocalRoute
open Cyc22.LengthInterface

theorem overlap_bound (L : Shore) : shared L ≤ low L := by
  obtain ⟨l,X,Y,h,_,_,_,r,u⟩ := original_bits L
  rw [←u,←r]
  exact Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2

/-- Union of two sets placed in opposite parity layers. -/
@[expose] def form (l : Bool) (X Y : Finset Key) : Shore :=
  X.image (label l) ∪ Y.image (label (!l))

theorem recorded (l : Bool) (X Y : Finset Key) :
    presents (form l X Y) l X Y :=
  present_image l X Y

theorem expose {U : Shore} {l : Bool} {X Y : Finset Key}
    (h : presents U l X Y) : U=form l X Y :=
  present_unique h (recorded _ _ _)

theorem display {U : Shore} {l : Bool} {X Y : Finset Key}
    (h : presents U l X Y) {i : Site} (hi : i ∈ U) :
    (∃ x∈X, label l x=i) ∨ (∃ y∈Y, label (!l) y=i) := by
  rw [expose h,form,Finset.mem_union,Finset.mem_image,Finset.mem_image] at hi
  exact hi

theorem shrink {U : Shore} {l : Bool} {X X₀ Y : Finset Key}
    (h : presents U l X Y) (sub : X₀ ⊆ X) : form l X₀ Y ⊆ U := by
  intro i hi
  rcases display (recorded _ _ _) hi with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
  · exact (h.zero x).mpr (sub hx)
  · exact (h.one y).mpr hy

theorem card_form (l : Bool) (X Y : Finset Key) :
    (form l X Y).card=X.card+Y.card :=
  ((recorded l X Y).split (fun _ => 0)).1

/-- Parity of the grid index as a Boolean. -/
def shade (i : Site) : Bool := decide (i.val%2=1)
/-- Grid index reduced to its residue key. -/
def placeKey (i : Site) : Key := (i.val : Key)

theorem marked : ∀ (l : Bool) (x : Key), shade (label l x)=l ∧
    placeKey (label l x)=x := by decide

theorem bit_label (l : Bool) (x : Key) : shade (label l x)=l := (marked l x).1
theorem key_label (l : Bool) (x : Key) : placeKey (label l x)=x := (marked l x).2

theorem one_label (l : Bool) : Function.Injective (label l) := by
  intro x y h
  simpa only [key_label] using congrArg placeKey h

theorem not_other (l : Bool) (x y : Key) : label l x ≠ label (!l) y := by
  intro e
  have h := congrArg shade e
  rw [bit_label,bit_label] at h
  cases l <;> simp at h

theorem reverse_form (l : Bool) (X Y : Finset Key) :
    form l X Y=form (!l) Y X := by
  simp only [form,Bool.not_not,Finset.union_comm]

theorem distinguish {l : Bool} {X Y M N : Finset Key}
    (e : form l X Y=form l M N) : X=M ∧ Y=N := by
  constructor
  · apply Finset.ext
    intro x
    rw [←(recorded l X Y).zero x,e,(recorded l M N).zero x]
  · apply Finset.ext
    intro x
    rw [←(recorded l X Y).one x,e,(recorded l M N).one x]

theorem handed {l f : Bool} {X Y M N : Finset Key}
    (e : form l X Y=form f M N) :
    (l=f ∧ X=M ∧ Y=N) ∨ (l=(!f) ∧ X=N ∧ Y=M) := by
  by_cases h : l=f
  · subst l
    exact .inl ⟨rfl,distinguish e⟩
  · have ne : l=(!f) := by cases l <;> cases f <;> simp_all
    rw [reverse_form f,←ne] at e
    exact .inr ⟨ne,distinguish e⟩

theorem read_form (l : Bool) (X Y : Finset Key) :
    high (form l X Y)=max X.card Y.card ∧
    low (form l X Y)=min X.card Y.card ∧
    shared (form l X Y)=(X∩Y).card := by
  obtain ⟨g,A,B,h,u,_,a,r,v⟩ := original_bits (form l X Y)
  rcases handed (expose h) with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · rw [max_eq_left u, min_eq_right u]
    exact ⟨a.symm,r.symm,v.symm⟩
  · rw [max_eq_right u, min_eq_left u, Finset.inter_comm]
    exact ⟨a.symm,r.symm,v.symm⟩

end Over

end Grading

end Cyc22.Rect
