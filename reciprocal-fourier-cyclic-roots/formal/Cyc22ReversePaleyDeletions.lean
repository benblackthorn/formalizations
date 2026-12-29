module

public import Cyc22ReversePaleyMoments

/-! The four deletions of the literal stencil, paired by reversing its parameter. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem tri_first (m h : F) :
    tri (m-4*h) (2*h) = {m-4*h,m-2*h,m+2*h} := by
  rw [tri,show m-4*h+2*h=m-2*h by ring,show m-4*h+3*(2*h)=m+2*h by ring]

theorem tri_second (m h : F) :
    tri (m-4*h) (8*h) = {m-4*h,m+4*h,m-2*h} := by
  have hj : m-4*h+3*(8*h)=m-2*h := by
    have hc : (11 : F) = 0 := by decide
    linear_combination 2*h*hc
  rw [tri,show m-4*h+8*h=m+4*h by ring,hj]

theorem first_inside (m h : F) : tri (m-4*h) (2*h) ⊆ stencil m h := by
  rw [tri_first]
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [stencil]

theorem second_inside (m h : F) : tri (m-4*h) (8*h) ⊆ stencil m h := by
  rw [tri_second]
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [stencil]

theorem tri_cases {m h : F} (hh : h ≠ 0) {D : Keys}
    (hd : D.card = 3) (hs : D ⊆ stencil m h) :
    ∃ j : F, (j = h ∨ j = -h) ∧
      (D = tri (m-4*j) (2*j) ∨ D = tri (m-4*j) (8*j)) := by
  obtain ⟨u,hu,hb,_⟩ := last_member hs (by rw [hd,stencil_card m hh])
  have he (j : F) (hj : j = h ∨ j = -h)
      (hn : u = m+4*j ∨ u = m+2*j) :
      D = tri (m-4*j) (2*j) ∨ D = tri (m-4*j) (8*j) := by
    have hnz : j ≠ 0 := by
      rcases hj with j1 | j1
      · rwa [j1]
      rw [j1]
      exact neg_ne_zero.mpr hh
    have hsub : D ⊆ stencil m j := by
      rcases hj with h1 | h1
      · rwa [h1]
      intro e he
      have hp := hs he
      simp only [stencil,Finset.mem_insert,Finset.mem_singleton] at hp
      rw [h1]
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [stencil,← sub_eq_add_neg,sub_neg_eq_add]
    rcases hn with hn | hn
    · left
      apply Finset.eq_of_subset_of_card_le
      · intro e hl
        have hl' := hsub hl
        rw [tri_first]
        simp only [stencil,Finset.mem_insert,Finset.mem_singleton] at hl'
        rcases hl' with j1 | j1 | j1 | j1
        · simp [j1]
        · simp [j1]
        · exact False.elim (hb (by rw [hn,← j1]; exact hl))
        simp [j1]
      rw [hd,tri_size _ (twice_live hnz)]
    right
    apply Finset.eq_of_subset_of_card_le
    · intro e hl
      have hl' := hsub hl
      rw [tri_second]
      simp only [stencil,Finset.mem_insert,Finset.mem_singleton] at hl'
      rcases hl' with j1 | j1 | j1 | j1
      · exact False.elim (hb (by rw [hn,← j1]; exact hl))
      · simp [j1]
      · simp [j1]
      simp [j1]
    rw [hd,tri_size _ (mul_ne_zero (by decide) hnz)]
  simp only [stencil,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with ha | ha | ha | ha
  · exact ⟨h,Or.inl rfl,he h (Or.inl rfl) (Or.inr ha)⟩
  · refine ⟨-h,Or.inr rfl,he _ (Or.inr rfl) (Or.inr ?_)⟩
    rw [ha,mul_neg,← sub_eq_add_neg]
  · exact ⟨h,Or.inl rfl,he h (Or.inl rfl) (Or.inl ha)⟩
  refine ⟨-h,Or.inr rfl,he _ (Or.inr rfl) (Or.inl ?_)⟩
  rw [ha,mul_neg,← sub_eq_add_neg]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
