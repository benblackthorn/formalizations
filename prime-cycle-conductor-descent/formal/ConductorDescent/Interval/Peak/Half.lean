module

public import ConductorDescent.Interval.Peak.LeastSide

/-!
# A product occupying less than half of an odd-order group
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

private theorem small {Y : Finset G} (odd : Odd (Fintype.card G))
    (g : ClosedGroup H) (s : Tight K m H Y)
    (tiny : 2*K.card < Fintype.card G) : 3*m ≤ 2*Fintype.card G := by
  have a := card_le_card (inside s.toBox g)
  have pos := card_pos.mpr s.right
  have dv := g.dvd' (stable s g)
  have le := Nat.le_of_dvd pos dv
  have e := s.size
  have t : Fintype.card G ≥ 2*Y.card + H.card := by
    have d := Nat.dvd_sub g.order (dvd_mul_of_dvd_right dv 2)
    have h := Nat.le_of_dvd (show 0 < Fintype.card G - 2*Y.card by omega) d
    omega
  obtain ⟨j,q⟩ := g.order
  have oj : Odd j := Odd.of_dvd_nat odd ⟨H.card,by rw [← mul_comm,← q]⟩
  obtain ⟨u,h⟩ := oj
  have large : 3 ≤ j := by
    by_contra! bad
    rw [show j = 1 by omega,mul_one] at q
    omega
  have := Nat.mul_le_mul_left H.card large
  omega

theorem half (b : Box K A B) (odd : Odd (Fintype.card G)) (tiny : 2*K.card < Fintype.card G) :
    3*(A.card+B.card) ≤ 2*Fintype.card G := by
  obtain ⟨x,hx⟩ := b.left
  obtain ⟨y,hy⟩ := b.right
  obtain ⟨m,H,Y,g,s,_⟩ := least_either (show K.Nonempty from ⟨_,b.edge hx hy⟩)
  rcases s with s|s
  · have l := small odd g s tiny
    have := s.bound b
    omega
  have l := small odd g s (by rwa [card_inv])
  have := s.bound b.flip
  omega

section

variable {T : Type u} [Fintype T]

/-- Indices whose images under f belong to A. -/
@[expose] noncomputable def pull (f : T → G) (A : Finset G) : Finset T :=
  univ.filter fun t => f t ∈ A

omit [Fintype G] [Group G] in
theorem mem_pull {f : T → G} {t : T} : t ∈ pull f A ↔ f t ∈ A := by simp [pull]

omit [Fintype G] [Group G] in
theorem pull_le {f : T → G} (inj : Function.Injective f) (A : Finset G) :
    (pull f A).card ≤ A.card := by
  rw [← card_image_of_injective _ inj]
  exact card_le_card (image_subset_iff.mpr fun _ h => mem_pull.mp h)

omit [Fintype G] [Group G] in
theorem pull_eq {f : T → G} (inj : Function.Injective f) (all : ∀ a ∈ A, ∃ x, f x = a) :
    (pull f A).card = A.card := by
  rw [← card_image_of_injective _ inj]
  apply congrArg Finset.card
  ext a
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_pull.mp hx
  intro ha
  obtain ⟨x,rfl⟩ := all a ha
  exact mem_image.mpr ⟨x,mem_pull.mpr ha,rfl⟩

end

end Rectangle

end ConductorDescent.Interval.Peak
