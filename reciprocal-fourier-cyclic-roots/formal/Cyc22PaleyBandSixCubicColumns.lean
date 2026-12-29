module

public import Cyc22PaleyBandSixCubicOrders
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

theorem column_mem {V : Shore} :
    V ∈ columns ↔ ∃ k, tripleAt k (keys V 0) ∧ tripleAt k (keys V 1) ∧
      keys V 0 ≠ keys V 1 := by
  rw [columns,Finset.mem_biUnion]
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨k,pack_at.mp (by rw [pack_keys]; exact h)⟩
  · rintro ⟨k,h⟩
    refine ⟨k,Finset.mem_univ _,?_⟩
    have e := pack_at.mpr h
    rw [pack_keys] at e
    exact e

theorem col_apart : (↑(Finset.univ : Keys) : Set F).PairwiseDisjoint atMean := by
  intro k _ l _ h
  apply Finset.disjoint_left.mpr
  intro V hk hl
  have hs : pack (keys V 0) (keys V 1) ∈ atMean k := by rw [pack_keys]; exact hk
  have ht : pack (keys V 0) (keys V 1) ∈ atMean l := by rw [pack_keys]; exact hl
  exact h (centre_unique (pack_at.mp hs).1 (pack_at.mp ht).1)

theorem column_count : columns.card = 2310 := by
  have he (k : F) : (atMean k).card = 210 := by
    rw [atMean,Finset.card_image_of_injective _ make_inj,ordered_size]
  rw [columns,Finset.card_biUnion col_apart]
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card]; decide

theorem all_positive (q : C22ProjectiveRoot) (r : ColLabel)
    {V : Shore} (h : V ∈ columns) : (row r,V) ∈ live q := by
  obtain ⟨_,hp,hn,hd⟩ := column_mem.mp h
  have he := positive q r hp hn hd
  rw [pack_keys] at he
  exact he

theorem column_stats {V : Shore} (h : V ∈ columns) :
    V.card = 6 ∧ majority V = 3 ∧ doubles V ≤ 1 := by
  obtain ⟨_,hp,hn,hd⟩ := column_mem.mp h
  have he := stats hp hn hd
  rw [pack_keys] at he
  exact he

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
