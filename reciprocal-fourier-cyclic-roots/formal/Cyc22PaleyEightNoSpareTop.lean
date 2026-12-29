module

public import Cyc22PaleyEightNoSpareValue

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {R C E : Keys} {S A : Signal} {x : F}

theorem top_live (hr : R.card = 8) (hc : C.card = 7) (hs : Within R S)
    (hz : Zeros C (ft q S)) (h : S ≠ 0) (hx : x ∉ C) : ft q S x ≠ 0 := by
  intro he
  apply h
  refine prime_cut (q := q) (C := insert x C) hs ?_ ?_
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hu
    · exact he
    exact hz t hu
  rw [hr,Finset.card_insert_of_notMem hx,hc]

theorem full_row (hr : R.card = 8) (hc : C.card = 7) (hs : Within R S)
    (hz : Zeros C (ft q S)) (h : S ≠ 0) (hx : x ∈ R) : S x ≠ 0 := by
  intro he
  apply h
  refine prime_cut (q := q) (X := R.erase x) ?_ hz ?_
  · intro t ht
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact ht he,hs _ ht⟩
  rw [Finset.card_erase_of_mem hx,hr,hc]

/-- Seven zeros and eight supported sites leave exactly four
possible nonzero coefficients in the opposite order. A point
outside those seven cannot equal twice the transform of a
subsignal selected on the same labels. -/
theorem exclude_spare (hr : R.card = 8) (hc : C.card = 7) (hs : Within R S)
    (hz : Zeros C (ft q S)) (h : S ≠ 0)
    (ha : Within E A) (he : ∀ u ∈ E, S u = A u) (hd : ft q S x = 2*ft q A x) :
    x ∈ C := by
  by_contra hx
  have hu := top_live hr hc hs hz h hx
  have hv : x ∈ Cᶜ := Finset.mem_compl.mpr hx
  have hy₀ : (Rᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,hr]
  have hz₀ : ((Cᶜ).erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hv,Finset.card_compl,ZMod.card,hc]
  obtain ⟨y,hy,ey⟩ := pack_three hy₀
  obtain ⟨z,hz',ez⟩ := pack_three hz₀
  have v : ∀ i, S (y i) = 0 := by
    intro i
    have ha' := in_sites y i
    rw [ey] at ha'
    exact Classical.byContradiction fun e => Finset.mem_compl.mp ha' (hs (y i) e)
  have u : x ∉ Sites z := by rw [ez]; exact Finset.notMem_erase _ _
  have w : Within (insert x (Sites z)) (ft q S) := by
    rw [ez,Finset.insert_erase hv]
    exact fun t ht => Finset.mem_compl.mpr fun ht' => ht (hz t ht')
  have k := three_missing q hz' u v w
  exact obstruction (negative_clean hy) hz'.1 hz'.2.1 hz'.2.2 hu hd (small_cost ha he (k.all w))

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
