module

public import Cyc22ReverseMirrorEight

/-! Cardinalities, overlaps and Fits belong to the two original shores. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem colour_sizes (U : Shore) {s t : Fin 2} (h : s ≠ t) :
    (keys U s).card + (keys U t).card = U.card ∧
    max (keys U s).card (keys U t).card = majority U ∧
    (keys U s ∩ keys U t).card = doubles U := by
  rcases parity_pair h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨key_total U,key_majority U,key_inter U⟩
  rw [add_comm,max_comm,Finset.inter_comm]
  exact ⟨key_total U,key_majority U,key_inter U⟩

theorem row_sizes {U : Shore} {s t : Fin 2} {a b : F} (hr : s ≠ t) (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t))) :
    U.card = 9 ∧ majority U = 5 ∧ doubles U = 0 := by
  have hs := z.large
  have ht := z.small
  rw [pulled_card a _ hb] at hs ht
  have hd : Disjoint (keys U s) (keys U t) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,rfl⟩ := (chart_bijective a hb).surjective x
    have j : e ∈ pulled a b (keys U s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    exact Finset.disjoint_left.mp z.apart j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  obtain ⟨h₁,h₂,h₃⟩ := colour_sizes U hr
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty] at h₃
  rw [hs,ht] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm,h₃.symm⟩

theorem column_sizes {V : Shore} {u v : Fin 2} (hc : u ≠ v)
    (hC : (keys V u).card = 8) (hD : (keys V v).card = 2) :
    V.card = 10 ∧ majority V = 8 ∧ doubles V ≤ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := colour_sizes V hc
  have h : (keys V u ∩ keys V v).card ≤ (keys V v).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [hC,hD] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm,by omega⟩

theorem actual_overlap {V : Shore} {u v : Fin 2} {m n : F}
    (hc : u ≠ v) (hn : n ≠ 0) (hd : pulled m n (keys V v) = tips)
    (he : (pulled m n (keys V u))ᶜ = visible) : doubles V = 2 := by
  have hs : keys V v ⊆ keys V u := by
    intro x hx
    obtain ⟨e,rfl⟩ := (chart_bijective m hn).surjective x
    have hh : e ∈ tips := by
      rw [← hd]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have ha : e ∉ visible := Finset.disjoint_left.mp
      (by decide : Disjoint tips visible) hh
    rw [← he] at ha
    have hb : e ∈ pulled m n (keys V u) := by simpa using ha
    exact (Finset.mem_filter.mp hb).2
  rw [← (colour_sizes V hc).2.2,Finset.inter_eq_right.mpr hs,
    ← pulled_card m (keys V v) hn,hd]
  decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
