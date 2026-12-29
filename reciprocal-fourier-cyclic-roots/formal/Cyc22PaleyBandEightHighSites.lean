module

public import Cyc22PaleyBandEightHighExtraction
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

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

/-- Here K is y minus the four missing row-majority residues;
H denotes the three physical column holes, before any centring. -/
structure Admitted (K H N : Keys) : Prop where
  four : K.card = 4
  nz : 0 ∉ K
  three : H.card = 3
  two : N.card = 2
  apart : Disjoint H N

/-- Parity masks built from reflected row keys, a singleton and two column sets. -/
@[expose] def labels (y : F) (b c : Bool) (K H N : Keys) : Masks :=
  (place b ((reflectKeys y K)ᶜ) {y},place c ((H ∪ N)ᶜ) N)

variable {q : C22ProjectiveRoot} {K H N : Keys}

theorem Admitted.row (h : Admitted K H N) (y : F) :
    ((reflectKeys y K)ᶜ).card = 7 ∧ y ∈ (reflectKeys y K)ᶜ := by
  refine ⟨by rw [key_compl,reflect_card,h.four],?_⟩
  apply Finset.mem_compl.mpr
  intro he
  obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp he
  exact h.nz ((sub_eq_self.mp hxy) ▸ hx)

theorem Admitted.column (h : Admitted K H N) :
    ((H ∪ N)ᶜ).card = 6 ∧ Disjoint ((H ∪ N)ᶜ) N := by
  refine ⟨?_,Finset.disjoint_left.mpr fun t h₁ h₂ =>
    Finset.mem_compl.mp h₁ (Finset.mem_union.mpr (.inr h₂))⟩
  rw [key_compl,Finset.card_union_of_disjoint h.apart,h.three,h.two]

theorem omitted {M : Keys} (hd : Disjoint M N) :
    (((M ∪ N)ᶜ ∪ N)ᶜ) = M := by
  ext x
  rw [Finset.mem_compl,Finset.mem_union,not_or,Finset.mem_compl,not_not,
    Finset.mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,
    fun h => ⟨Or.inl h,fun h' => Finset.disjoint_left.mp hd h h'⟩⟩

theorem Admitted.realize (h : Admitted K H N) (v : Circuit q K H N)
    (y : F) (b c : Bool) : labels y b c K H N ∈ sector q := by
  obtain ⟨hx,hy⟩ := h.row y
  obtain ⟨hm,hd⟩ := h.column
  have hv : Circuit q (reflectKeys y (((reflectKeys y K)ᶜ)ᶜ)) H N := by
    rw [compl_compl,reflect_twice]
    exact v
  obtain ⟨A,B,w⟩ :=
    circuit_channels (M := (H ∪ N)ᶜ) hy h.apart rfl hv
  have hu := place_stats b ((reflectKeys y K)ᶜ) {y}
  have ht := place_stats c ((H ∪ N)ᶜ) N
  rw [hx,Finset.card_singleton] at hu
  rw [hm,h.two,Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty] at ht
  obtain ⟨h₀,_,h₁⟩ := split_numbers (place b ((reflectKeys y K)ᶜ) {y})
  refine Finset.mem_filter.mpr ⟨membership.mpr
    ⟨⟨hu.1,ht.1⟩,?_,place_loss w b c⟩,hu.2.1,ht.2.1⟩
  change majority (place b ((reflectKeys y K)ᶜ) {y}) + doubles (place c ((H ∪ N)ᶜ) N) ≤
      (place c ((H ∪ N)ᶜ) N).card ∧
    doubles (place b ((reflectKeys y K)ᶜ) {y}) + majority (place c ((H ∪ N)ᶜ) N) ≤
      (place c ((H ∪ N)ᶜ) N).card
  omega

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
