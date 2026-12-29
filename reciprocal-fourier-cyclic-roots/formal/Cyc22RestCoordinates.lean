module

public import Cyc22RestSigns

/-! Coordinates for two missing rows and three frequencies, with arbitrary centers. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem two_points {S : Keys} (hs : S.card = 2) :
    ∃ x y : F, x ≠ y ∧ S = {x,y} := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hc : (S.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hs]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
  have hn : x ≠ y := by
    intro he
    have hn : x ∉ S.erase x := by simp
    apply hn
    rw [hy, he]; simp
  exact ⟨x, y, hn, by rw [← hy, Finset.insert_erase hx]⟩

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

private theorem shift_ne {i j : F} (h : i ≠ j) (e : F) : i-e ≠ j-e := by
  intro he
  apply h
  calc
    i = i-e+e := by ring
    _ = j := by rw [he]; ring

theorem pair_about {S : Keys} (hs : S.card = 2) (e : F) :
    ∃ t w : F, t ≠ w ∧ e+t ∈ S ∧ e+w ∈ S := by
  obtain ⟨p, r, h, he⟩ := two_points hs
  refine ⟨p-e, r-e, shift_ne h _, ?_, ?_⟩
  · rw [show e+(p-e)=p by ring, he]; simp
  · rw [show e+(r-e)=r by ring, he]; simp

theorem three_about {S : Keys} (hs : S.card = 3) (c : F) :
    ∃ x y z : F, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {c+x,c+y,c+z} := by
  obtain ⟨i, j, k, hi, hj, hk, he⟩ := three_points hs
  refine ⟨i-c, j-c, k-c, shift_ne hi _, shift_ne hj _,
    shift_ne hk _, ?_⟩
  rw [show c+(i-c)=i by ring, show c+(j-c)=j by ring, show c+(k-c)=k by ring, he]

theorem frequency_center {S : Keys} (hs : S.card = 3) :
    ∃ e i j k : F, i+j+k = 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S = {e+i,e+j,e+k} := by
  obtain ⟨x, y, z, hi, hj, hk, he⟩ := three_points hs
  let e := (x+y+z)/3
  refine ⟨e, x-e, y-e, z-e, ?_, shift_ne hi _, shift_ne hj _,
    shift_ne hk _, ?_⟩
  · have h3 : (3 : F) ≠ 0 := by decide
    unfold e
    field_simp; ring
  · rw [show e+(x-e)=x by ring, show e+(y-e)=y by ring, show e+(z-e)=z by ring, he]

theorem spatial_center {S : Keys} (hs : S.card = 2) :
    ∃ c a : F, a ≠ 0 ∧ c + -a ∈ S ∧ c+a ∈ S := by
  obtain ⟨x, y, h, he⟩ := two_points hs
  have h2 : (2 : F) ≠ 0 := by decide
  let c := (x+y)/2
  let a := (y-x)/2
  refine ⟨c, a, div_ne_zero (sub_ne_zero.mpr h.symm) h2, ?_, ?_⟩
  · have eq : c + -a = x := by unfold c a; field_simp; ring
    rw [eq, he]; simp
  · have eq : c+a = y := by unfold c a; field_simp; ring
    rw [eq, he]; simp

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
