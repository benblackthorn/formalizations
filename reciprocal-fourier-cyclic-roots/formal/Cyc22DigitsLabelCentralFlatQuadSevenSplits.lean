module

public import Cyc22DigitsLabelCentralFlatQuadSevenLedger

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

variable {g : Sheet} {G : Finset Sheet} {L M : Triple} {δ : F}

/-- Residues outside the union of the two panel sets. -/
abbrev Paint.fixed (c : Paint) := (c.n ∪ c.p)ᶜ

/-- Subsets of the free positions used to complete a five-site set. -/
abbrev Paint.choices (c : Paint) :=
  (Finset.powersetCard (5-c.n.card) c.fixed).image fun r =>
    (⟨(c.fixed \ r) ∪ c.n,r ∪ c.n⟩ : Sheet)

/-- Sheet with the two column sets exchanged. -/
abbrev Sheet.swap (g : Sheet) : Sheet := ⟨g.j,g.d⟩

theorem restore_sheet (f : Frame Y T D J) (c : Paint)
    (hn : Low.nodes D J = c.n) (hp : rest D J = c.p) :
    (⟨D,J⟩ : Sheet) ∈ c.choices := by
  refine Finset.mem_image.mpr ⟨J \ D,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [Paint.fixed,← hn,← hp,Low.nodes,rest]
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,Finset.mem_compl] at hx ⊢
    tauto
  · have hs := Finset.card_sdiff_add_card_inter J D
    rw [Finset.inter_comm,f.j] at hs
    rw [← hn,Low.nodes]
    omega
  have hl : (c.fixed \ (J \ D)) ∪ c.n = D := by
    ext x
    rw [Paint.fixed,← hn,← hp,Low.nodes,rest]
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,Finset.mem_compl]
    tauto
  have hr : (J \ D) ∪ c.n = J := by
    ext x
    rw [← hn,Low.nodes]
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    tauto
  change (⟨(c.fixed \ (J \ D)) ∪ c.n,(J \ D) ∪ c.n⟩ : Sheet) = ⟨D,J⟩
  rw [hl,hr]

/-- At most six or twenty ways of splitting each fixed blank
set. Every one is listed directly or in reversed orientation. -/
theorem split_cut (i : Fin 15) :
    (paint i).choices ⊆ localSheets i ∪ (localSheets i).image Sheet.swap := by
  fin_cases i <;> decide +kernel

theorem sheet_mem {i : Fin 15} (h : g ∈ localSheets i) : g ∈ sheets :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
