module

public import Cyc22ReversePaleyMarked

/-! Every distinct twin pair on a three-shift column is recovered in the same chart. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem recover_twin {x y : F} {D : Keys} (hd : D.card = 3)
    (hxy : x ≠ y) (hw : Twins D x y) :
    ∃ r d : F, d ≠ 0 ∧ D = tri r d ∧ ({x,y} : Keys) ⊆ marks r d := by
  obtain ⟨m,h,hh,hx,hy⟩ := split_pair hxy
  have hs : D ⊆ stencil m h := (twin_stencil hh D).mp (by rw [← hx,← hy]; exact hw)
  obtain ⟨j,hj,hu⟩ := tri_cases hh hd hs
  have hj0 : j ≠ 0 := by
    rcases hj with j1 | j1
    · rwa [j1]
    rw [j1]
    exact neg_ne_zero.mpr hh
  have hp : ({x,y} : Keys) = {m+j,m-j} := by
    rw [hx,hy]
    rcases hj with j1 | j1
    · rw [j1]
    rw [j1,sub_neg_eq_add,← sub_eq_add_neg]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]
  rcases hu with hu | hu
  · refine ⟨_,_,twice_live hj0,hu,?_⟩
    rw [hp,(first_formula m j).1,(first_formula m j).2]
    exact fun _ h0 => Finset.mem_union.mpr (Or.inl h0)
  refine ⟨_,_,mul_ne_zero (by decide : (8:F) ≠ 0) hj0,hu,?_⟩
  rw [hp,(second_formula m j).1,(second_formula m j).2]
  exact fun _ h0 => Finset.mem_union.mpr (Or.inr h0)

theorem paired_chart {E D : Keys} (hd : D.card = 3) :
    Paired E D ↔ ∃ r d : F, d ≠ 0 ∧ D = tri r d ∧ E = marks r d := by
  constructor
  · intro h
    have he := h.size
    obtain ⟨x,y,z,u,hxy,hzu,_,h0,h1,h2⟩ := h
    obtain ⟨r,d,h3,h4,h5⟩ := recover_twin hd hxy h1
    obtain ⟨s,t,h6,h7,h8⟩ := recover_twin hd hzu h2
    obtain ⟨rfl,rfl⟩ := tri_unique h3 h6 (h4.symm.trans h7)
    refine ⟨_,_,h3,h4,?_⟩
    apply Finset.eq_of_subset_of_card_le
    · rw [h0]
      exact fun _ hx => (Finset.mem_union.mp hx).elim (fun h => h5 h) (fun h => h8 h)
    rw [he,(actual_pairs _ h3).size]
  rintro ⟨r,d,h,rfl,rfl⟩
  exact actual_pairs r h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
