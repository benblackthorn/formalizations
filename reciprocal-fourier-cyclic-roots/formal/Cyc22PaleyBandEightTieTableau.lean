module

public import Cyc22PaleyBandEightTieInput
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- Here K is y minus the four missing row-majority residues;
H denotes the three physical column holes, before any centring. -/
structure Tableau (K H N : Keys) : Prop where
  four : K.card = 4
  nz : 0 ∉ K
  three : H.card = 3
  minus : N.card = 4
  apart : Disjoint H N

variable {q : C22ProjectiveRoot} {K H N : Keys}

theorem Tableau.row (h : Tableau K H N) (y : F) :
    ((reflectKeys y K)ᶜ).card = 7 ∧ y ∈ (reflectKeys y K)ᶜ := by
  refine ⟨by rw [key_compl,reflect_card,h.four],?_⟩
  apply Finset.mem_compl.mpr
  intro he
  obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp he
  exact h.nz ((sub_eq_self.mp hxy) ▸ hx)

theorem Tableau.column (h : Tableau K H N) :
    ((H ∪ N)ᶜ).card = 4 ∧ Disjoint ((H ∪ N)ᶜ) N := by
  refine ⟨?_,Finset.disjoint_left.mpr fun t h₁ h₂ =>
    Finset.mem_compl.mp h₁ (Finset.mem_union.mpr (.inr h₂))⟩
  rw [key_compl,Finset.card_union_of_disjoint h.apart,h.three,h.minus]

theorem Tableau.realize (h : Tableau K H N) (v : Circuit q K H N)
    (y : F) (b : Bool) : labels y b false K H N ∈ tied q := by
  obtain ⟨hx,hy⟩ := h.row y
  obtain ⟨hm,hd⟩ := h.column
  have hv : Circuit q (reflectKeys y (((reflectKeys y K)ᶜ)ᶜ)) H N := by
    rw [compl_compl,reflect_twice]
    exact v
  obtain ⟨A,B,w⟩ :=
    circuit_channels (M := (H ∪ N)ᶜ) hy h.apart rfl hv
  have hu := place_stats b ((reflectKeys y K)ᶜ) {y}
  have ht := place_stats false ((H ∪ N)ᶜ) N
  rw [hx,Finset.card_singleton] at hu
  rw [hm,h.minus,Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty] at ht
  obtain ⟨h₀,_,h₁⟩ := split_numbers (place b ((reflectKeys y K)ᶜ) {y})
  refine Finset.mem_filter.mpr ⟨membership.mpr
    ⟨⟨hu.1,ht.1⟩,?_,place_loss w b false⟩,hu.2.1,ht.2.1⟩
  change majority (place b ((reflectKeys y K)ᶜ) {y}) + doubles (place false ((H ∪ N)ᶜ) N) ≤
      (place false ((H ∪ N)ᶜ) N).card ∧
    doubles (place b ((reflectKeys y K)ᶜ) {y}) + majority (place false ((H ∪ N)ᶜ) N) ≤
      (place false ((H ∪ N)ᶜ) N).card
  omega

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
