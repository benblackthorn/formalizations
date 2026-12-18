module

public import ConductorDescent.Interval.Peak.Cosets

/-!
# A smallest side through the identity is a subgroup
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

omit [Fintype G] in
theorem as_group (s : Tight K m A B) (unit : 1 ∈ A)
    (small : A.card ≤ B.card)
    (min : ∀ C D, Tight K m C D → A.card ≤ C.card) : ClosedGroup A := by
  have eq (u : G) (hu : u ∈ A) : A = {u} * A := by
    have tr := s.shift u
    have inside : (A ∩ ({u} * A)).Nonempty :=
      ⟨u,mem_inter.mpr ⟨hu,mem_mul.mpr ⟨u,mem_singleton_self _,1,unit,mul_one _⟩⟩⟩
    have low : A.card + ({u} * A).card ≤ m := by
      rw [card_singleton_mul]
      have := s.size
      omega
    have q := min _ _ (s.slide tr inside (s.meet tr low inside))
    have e : A ∩ ({u} * A) = A := eq_of_subset_of_card_le inter_subset_left q
    exact e.symm.trans (eq_of_subset_of_card_le inter_subset_right (by rwa [card_singleton_mul]))
  refine ⟨unit,?_,?_⟩
  · intro u hu v hv
    rw [eq u hu]
    exact mem_mul.mpr ⟨u,mem_singleton_self _,v,hv,rfl⟩
  intro u hu
  have mem : 1 ∈ ({u} * A) := (eq u hu) ▸ unit
  obtain ⟨x,hx,y,hy,h⟩ := mem_mul.mp mem
  rw [mem_singleton.mp hx] at h
  rwa [inv_eq_of_mul_eq_one_right h]

theorem least_side (s : Tight K m A B) (small : A.card ≤ B.card) :
    ∃ H Y, ClosedGroup H ∧ Tight K m H Y ∧ H.card ≤ A.card := by
  obtain ⟨U,V,r,q⟩ := least (Tight K m) ⟨_,_,s⟩
  have first := q A B s
  have se := s.size
  have re := r.size
  obtain ⟨t,ht⟩ := r.left
  have tr := r.shift t⁻¹
  refine ⟨_,_,as_group tr ?_ ?_ ?_,tr,by rwa [card_singleton_mul]⟩
  · exact mem_mul.mpr ⟨_,mem_singleton_self _,t,ht,inv_mul_cancel _⟩
  · rw [card_singleton_mul,card_singleton_mul]
    omega
  rw [card_singleton_mul]
  exact q

omit [Fintype G] in
theorem stable (s : Tight K m H B) (g : ClosedGroup H) :
    ∀ ⦃t⦄, t ∈ H → ∀ ⦃x⦄, x ∈ B → t*x ∈ B := by
  intro t ht x hx
  apply s.close'
  intro u hu
  have h := s.edge (g.mul (g.inv ht) hu) hx
  simpa [mul_assoc] using h

omit [Fintype G] in
theorem multiple (s : Tight K m H B) (g : ClosedGroup H) : H.card ∣ m := by
  rw [← s.size]
  exact dvd_add (dvd_refl _) (g.dvd' (stable s g))

omit [Fintype G] in
theorem inside (s : Box K H B) (g : ClosedGroup H) : B ⊆ K := by
  intro x hx
  simpa using s.edge g.unit hx

theorem least_either (a : K.Nonempty) :
    ∃ m H Y, ClosedGroup H ∧ (Tight K m H Y ∨ Tight K⁻¹ m H Y) ∧ H.card ≤ Y.card := by
  obtain ⟨m,A,B,s⟩ := maximum a
  rcases le_total A.card B.card with le | le
  · obtain ⟨H,Y,g,e,l⟩ := least_side s le
    have := s.size
    have := e.size
    exact ⟨_,_,_,g,.inl e,by omega⟩
  obtain ⟨H,Y,g,e,l⟩ := least_side s.flip le
  have := s.size
  have := e.size
  exact ⟨_,_,_,g,.inr e,by omega⟩

end Rectangle

end ConductorDescent.Interval.Peak
