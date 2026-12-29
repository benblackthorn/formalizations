module

public import Cyc22ReversePaleyLayer
public import Cyc22SquareIncidence
public import Cyc22PaleyAdjacentInput

/-! Exact two-way carrier correspondence on the original ordered field. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

/-- Selected sites of row majority at most six satisfying the Paley row condition. -/
noncomputable abbrev block (q : C22ProjectiveRoot) (c : ℕ) : Finset Masks :=
  ((other q).filter fun p => ¬ 6 < majority p.1).filter fun p =>
    paleyRows p.1 ∧ majority p.2 = c

theorem in_block {q : C22ProjectiveRoot} {c : ℕ} {U V : Shore} (hc : c = 8 ∨ c = 7) :
    (U,V) ∈ block q c ↔ paleyRows U ∧ Layer c V := by
  simp only [block,other,positiveSites,Finset.mem_filter,mem_shape]
  constructor
  · rintro ⟨⟨⟨⟨⟨_,hv⟩,_,hp⟩,_⟩,_⟩,h,hm⟩
    obtain ⟨u,v,hu,hn,hs⟩ := side_order hv hm
    exact ⟨h,u,v,hu,hn,hs,(physical_window hc h hu hn hs).mp hp⟩
  rintro ⟨h,u,v,hu,hn,hs,hp⟩
  obtain ⟨hx,hy,_⟩ := paley_no_double h
  obtain ⟨hv,hm,hf⟩ := layer_data hc h hu hn hs
  have hz := (physical_window (q := q) hc h hu hn hs).mpr hp
  exact ⟨⟨⟨⟨⟨hx,hv⟩,hf,hz⟩,by omega⟩,by omega⟩,h,hm⟩

theorem product_size {α : Type} (q : C22ProjectiveRoot)
    {c : ℕ} (hc : c = 8 ∨ c = 7) (L : Finset α) (f : α → Shore)
    (onto : ∀ V, Layer c V ↔ ∃ p ∈ L, f p = V)
    (inj : ∀ {p r}, p ∈ L → r ∈ L → f p = f r → p = r) :
    (block q c).card = 2*11*10*L.card := by
  let enc : Directed × α → Masks := fun p => (lead p.1,f p.2)
  have he : block q c = (directed.product L).image enc := by
    ext p
    obtain ⟨U,V⟩ := p
    rw [in_block hc,lead_onto,onto]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,y,hy,rfl⟩
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    intro h
    obtain ⟨⟨x,y⟩,hp,hf⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact ⟨⟨x,hx,congrArg Prod.fst hf⟩,y,hy,congrArg Prod.snd hf⟩
  have hi : Set.InjOn enc ↑(directed.product L) := by
    intro x hx y hy heq
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_product.mp hy
    exact Prod.ext (lead_inj h1 h3 (congrArg Prod.fst heq)) (inj h2 h4 (congrArg Prod.snd heq))
  rw [he,Finset.card_image_of_injOn hi,Finset.product_eq_sprod,Finset.card_product,
    directed_card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
