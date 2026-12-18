module

public import ConductorDescent.Interval.Peak.BothPeriods

/-!
# Choosing a smallest side beyond the singleton cosets
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {e f : Edge p G}

/-- A tight rectangle with both side lengths greater than h. -/
structure Proper (K : Finset G) (m h : ℕ) (A B : Finset G) : Prop
    extends Tight K m A B where
  l : h < A.card
  r : h < B.card

omit [Fintype G] in
theorem Proper.flip (a : Proper K m h A B) : Proper K⁻¹ m h B A :=
  ⟨a.toTight.flip,a.r,a.l⟩

/-- A proper rectangle whose first side is shortest among all proper rectangles. -/
structure Short (K : Finset G) (m h : ℕ) (A B : Finset G) : Prop
    extends Proper K m h A B where
  both : ∀ ⦃C D⦄, Proper K m h C D → A.card ≤ C.card ∧ A.card ≤ D.card

theorem Frame.original (q : Frame p K m H J) (eq : e.support = K) :
    Proper K m H.card (e.left*H) (e.right*J) := by
  have a := e.sizes
  have b := q.card
  have u := q.lo
  have l := card_le_card (q.left.inside e.left)
  have r := card_le_card (q.right.inside e.right)
  exact ⟨q.cover eq,by omega,by omega⟩

theorem least_proper (q : Frame p K m H J) (w : Joined e f K) :
    (∃ A B, Short K m H.card A B) ∨ (∃ A B, Short K⁻¹ m J.card A B) := by
  obtain ⟨A,B,a,h⟩ := least (Proper K m H.card) ⟨_,_,q.original w.first⟩
  obtain ⟨C,D,c,k⟩ := least (Proper K⁻¹ m H.card) ⟨_,_,a.flip⟩
  rcases le_total A.card C.card with le|le
  · exact .inl ⟨_,_,a,fun U V r => ⟨h U V r,le.trans (k V U r.flip)⟩⟩
  right
  rw [q.eq]
  refine ⟨_,_,c,fun U V r => ⟨k U V r,le.trans (h V U ?_)⟩⟩
  have := r.flip
  rwa [inv_inv] at this

theorem Short.width (a : Short K m H.card A B) (q : Frame p K m H J) (eq : e.support=K) :
    A.card + 1 ≤ p := by
  have h := a.both (q.original eq)
  have same := (q.cover eq).size
  have sy := e.sizes
  have fe := card_le_card (q.left.inside e.left)
  have ge := card_le_card (q.right.inside e.right)
  have small := q.card
  have c := q.scale
  rcases small with u|u
  · omega
  obtain ⟨r,hr⟩ := (q.parts (q.cover eq)).1
  obtain ⟨s,hs⟩ := (q.parts (q.cover eq)).2
  rw [u] at hr hs
  omega

theorem Short.gap (a : Short K m H.card A B) (q : Frame p K m H J)
    (more : A.card ≠ 2*H.card) : 3*H.card ≤ A.card := by
  obtain ⟨k,e⟩ := (q.parts a.toTight).1
  have l := a.l
  rcases q.card with h|h <;> rw [h] at e <;> omega

end Rectangle

end ConductorDescent.Interval.Peak
