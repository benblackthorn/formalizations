module

public import ConductorDescent.Interval.SignedArrange
import Mathlib.Algebra.BigOperators.Fin

/-!
# The four placements of a signed row
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}

theorem Sixteen.place (h : Sixteen k A) (hk : 0 < k) (n : Fintype.card G = 16)
    (row : IsRow k A) : ∃ L : Layout k A,
      (L.s = 0 ∧ Negative k 5 7 A) ∨ (L.s = 1 ∧ Positive k 5 5 A) := by
  rcases h with neg | pos
  · have keep := neg
    obtain ⟨_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,eq⟩ := neg
    have sh : Shape (Fintype.card G) 5 7 0 := by rw [n]; unfold Shape; omega
    have letters (i : Fin 3) : ![x,y,z] i ∈ roots k := by fin_cases i; exacts [hx,hy,hz]
    obtain ⟨L,_,_,s⟩ := layout hk row sh letters (.inl ⟨rfl,by
      simpa [sizes,Fin.sum_univ_succ] using eq⟩)
    exact ⟨L,.inl ⟨s,keep⟩⟩
  have keep := pos
  obtain ⟨_,eq,_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,rfl⟩ := pos
  have sh : Shape (Fintype.card G) 5 5 1 := by rw [n]; unfold Shape; omega
  have letters (i : Fin 3) : ![x,y,z] i ∈ roots k := by fin_cases i; exacts [hx,hy,hz]
  obtain ⟨L,_,_,s⟩ := layout hk row sh letters (.inr ⟨rfl,by
    simpa [sizes,Fin.sum_univ_succ] using eq⟩)
  exact ⟨L,.inr ⟨s,keep⟩⟩

theorem Eighteen.place (h : Eighteen k A) (hk : 0 < k) (n : Fintype.card G = 18)
    (row : IsRow k A) : Nonempty (Layout k A) := by
  rcases h with neg | pos
  · obtain ⟨_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,eq⟩ := neg
    have sh : Shape (Fintype.card G) 7 5 0 := by rw [n]; unfold Shape; omega
    have letters (i : Fin 3) : ![y,z,x] i ∈ roots k := by fin_cases i; exacts [hy,hz,hx]
    obtain ⟨L,_⟩ := layout hk row sh letters (.inl ⟨rfl,by
      rw [eq,add_comm,add_assoc]
      simp [sizes,Fin.sum_univ_succ]⟩)
    exact ⟨L⟩
  obtain ⟨_,eq,_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,rfl⟩ := pos
  have sh : Shape (Fintype.card G) 5 7 1 := by rw [n]; unfold Shape; omega
  have letters (i : Fin 3) : ![x,y,z] i ∈ roots k := by fin_cases i; exacts [hx,hy,hz]
  obtain ⟨L,_⟩ := layout hk row sh letters (.inr ⟨rfl,by
    simpa [sizes,Fin.sum_univ_succ] using eq⟩)
  exact ⟨L⟩

end ConductorDescent.Interval.SignedEven
