module

public import Cyc22BandEightConstantColumnsChart

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantColumns

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (level)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (opp)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (by_keys fork)

/-- Column masks sharing a fixed parity, center and sign bit. -/
@[expose] def fibre (p : Tag) : Finset Shore := (choices p).image (column p)

/-- Union of the constant column families over all tags. -/
@[expose] def columns : Finset Shore := Finset.univ.biUnion fibre

theorem mem_fibre {p : Tag} {V : Shore} :
    V ∈ fibre p ↔ keys V p.1 = long p ∧ keys V (opp p.1) ∈ choices p := by
  rw [fibre,Finset.mem_image]
  constructor
  · rintro ⟨N,hN,rfl⟩
    rw [read_long,read_short]
    exact ⟨rfl,hN⟩
  · rintro ⟨hL,hN⟩
    refine ⟨_,hN,?_⟩
    apply by_keys
    intro i
    rcases fork i p.1 with h | h
    · rw [h,read_long,hL]
    · rw [h,read_short]

theorem fibre_spec {p : Tag} {V : Shore} (h : V ∈ fibre p) :
    V.card = 8 ∧ majority V = 5 ∧ doubles V = 0 := by
  obtain ⟨hl,hm⟩ := mem_fibre.mp h
  obtain ⟨sub,h3⟩ := choice_iff.mp hm
  have empty : long p ∩ keys V (opp p.1) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
      exact (Finset.disjoint_left.mp (apart p) h₁ (sub h₂)).elim
    · simp
  have e := ConstantRows.oriented_sizes V p.1
  rw [hl, long_card, h3, empty, Finset.card_empty] at e
  exact ⟨e.1.symm,e.2.1.symm,e.2.2.symm⟩

theorem mem_columns {V : Shore} :
    V ∈ columns ↔ ∃ (β : Fin 2) (a s : K), (s = 1 ∨ s = -1) ∧
      keys V β = level a s ∧ keys V (opp β) ⊆ level a (-s) ∧
      (keys V (opp β)).card = 3 := by
  rw [columns,Finset.mem_biUnion]
  constructor
  · rintro ⟨p,_,h⟩
    obtain ⟨hl,hm⟩ := mem_fibre.mp h
    exact ⟨p.1,p.2.1,mark p.2.2,sign _,hl,choice_iff.mp hm⟩
  · rintro ⟨β,a,s,hs,hl,hn⟩
    obtain ⟨j,rfl⟩ := sign_onto hs
    refine ⟨(β,a,j),Finset.mem_univ _,mem_fibre.mpr ?_⟩
    exact ⟨hl,choice_iff.mpr hn⟩

theorem columns_spec {V : Shore} (h : V ∈ columns) :
    V.card = 8 ∧ majority V = 5 ∧ doubles V = 0 := by
  rw [columns,Finset.mem_biUnion] at h
  obtain ⟨_,_,hp⟩ := h
  exact fibre_spec hp

end ConstantColumns
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
