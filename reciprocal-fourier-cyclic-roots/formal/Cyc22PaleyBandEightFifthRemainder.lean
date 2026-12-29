module

public import Cyc22PaleyBandEightFifthDeletion
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Three chosen minus columns; the other two on that same level
remain actual holes, as does the same central residue. -/
structure Selection (e : F) (S : Keys) : Prop where
  sign : Polarity e
  inner : S ⊆ layer5 (-e)
  size : S.card = 3

/-- Unused residues on the opposite fifth-power level. -/
@[expose] def remnant (e : F) (S : Keys) := layer5 (-e) \ S
/-- Zero adjoined to the unused opposite-level residues. -/
@[expose] def vacant (e : F) (S : Keys) := insert 0 (remnant e S)

variable {e : F} {S : Keys}

theorem Selection.missing (s : Selection e S) : 0 ∉ remnant e S :=
  fun h => outside (flip_sign s.sign) (Finset.mem_sdiff.mp h).1

theorem Selection.occupied (s : Selection e S) : 0 ∉ S :=
  fun h => outside (flip_sign s.sign) (s.inner h)

theorem Selection.disjoint (s : Selection e S) : Disjoint (vacant e S) S := by
  apply Finset.disjoint_left.mpr
  intro t ht hn
  rcases Finset.mem_insert.mp ht with he|he
  · exact s.occupied (he ▸ hn)
  · exact (Finset.mem_sdiff.mp he).2 hn

theorem Selection.holes (s : Selection e S) : (vacant e S).card = 3 := by
  rw [vacant,Finset.card_insert_of_notMem s.missing,remnant,
    Finset.card_sdiff_of_subset s.inner,layer5_card (flip_sign s.sign),s.size]

theorem Selection.cover (s : Selection e S) :
    remnant e S ∪ S = layer5 (-e) := by
  ext t
  rw [Finset.mem_union,remnant,Finset.mem_sdiff]
  constructor
  · rintro (⟨h,_⟩|h)
    · exact h
    · exact s.inner h
  · intro ht
    by_cases hn : t ∈ S
    · exact .inr hn
    · exact .inl ⟨ht,hn⟩

theorem Selection.large (s : Selection e S) :
    (vacant e S ∪ S)ᶜ = layer5 e := by
  ext t
  rw [Finset.mem_compl,Finset.mem_union,vacant,Finset.mem_insert,or_assoc,
    ← Finset.mem_union,s.cover]
  constructor
  · intro h
    have ht : t ∈ layer5 e ∪ layer5 (-e) := by
      rw [partition5 s.sign]
      exact Finset.mem_erase.mpr ⟨fun he => h (.inl he),Finset.mem_univ _⟩
    exact (Finset.mem_union.mp ht).resolve_right fun hh => h (.inr hh)
  · rintro ht (h|h)
    · exact outside s.sign (h ▸ ht)
    · exact Finset.disjoint_left.mp (signed_apart s.sign) ht h

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
