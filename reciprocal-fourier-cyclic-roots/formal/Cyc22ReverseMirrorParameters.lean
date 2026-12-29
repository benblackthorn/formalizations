module

public import Cyc22ReverseMirrorBuild
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-! The two physical parities and two independently chosen unordered pairs. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- All two-element residue subsets. -/
@[expose] def pairs : Finset Keys := Finset.powersetCard 2 Finset.univ

/-- All choices of a parity tag and a residue pair. -/
@[expose] def choices : Finset Part := Finset.univ.product pairs

/-- Independent choices of the row and column parameters. -/
@[expose] def parameters : Finset Mark := choices.product choices

theorem parameters_mem {p : Mark} :
    p ∈ parameters ↔ p.1.2.card = 2 ∧ p.2.2.card = 2 := by
  simp [parameters,choices,pairs,Finset.mem_powersetCard]

theorem choices_size : choices.card = 2*55 := by
  rw [choices,Finset.product_eq_sprod,Finset.card_product,pairs,Finset.card_powersetCard,
    Finset.card_univ,Finset.card_univ,Fintype.card_fin,ZMod.card]; decide

theorem parameters_size : parameters.card = 12100 := by
  rw [parameters,Finset.product_eq_sprod,Finset.card_product,choices_size]

attribute [local irreducible] parameters choices

theorem forward (q : C22ProjectiveRoot) {p : Mark} (hp : p ∈ parameters) :
    encode p ∈ selected q ∧ decode (encode p) = p ∧
      doubles (encode p).1 = 0 ∧ doubles (encode p).2 = 2 := by
  rcases p with ⟨⟨s,H⟩,⟨u,T⟩⟩
  obtain ⟨hs,hu⟩ := parameters_mem.mp hp
  obtain ⟨a,b,hb,hh⟩ := normalize_pair (D := H) hs
  obtain ⟨m,n,hn,ht⟩ := normalize_pair (D := T) hu
  obtain ⟨z,hy,h₁⟩ := row_build hb hh (colour_ne s)
  obtain ⟨hm,hd,he,h₂⟩ := col_build hn ht (colour_ne u)
  have h : Normal (buildRow (s,H)) (buildCol (u,T)) :=
    ⟨s,otherBit s,u,otherBit u,a,b,m,n,colour_ne s,colour_ne u,hb,hn,z,hy,hm,hd,he⟩
  exact ⟨(selected_iff (q := q)).mpr h,Prod.ext h₁ h₂,
    (row_sizes (colour_ne s) hb z).2.2,actual_overlap (colour_ne u) hn hd he⟩

theorem recover {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ selected q) :
    decode p ∈ parameters ∧ encode (decode p) = p := by
  rcases p with ⟨U,V⟩
  obtain ⟨s,t,u,v,a,b,m,n,hr,hc,hb,hn,z,hy,hm,hd,he⟩ := selected_iff.mp hp
  have hh := holes z
  have hD := pull_size hn hd
  have r := read_row hr hb hh z
  have c := read_col hc hm hD
  change (readRow U,readCol V) ∈ parameters ∧ encode (readRow U,readCol V) = (U,V)
  rw [r,c]
  exact ⟨parameters_mem.mpr ⟨pull_size hb hh,hD⟩,
    Prod.ext (write_row hr hb hh z hy) (write_col hc hn hd he)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
