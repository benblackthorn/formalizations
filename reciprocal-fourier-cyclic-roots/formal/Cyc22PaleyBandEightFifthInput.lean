module

public import Cyc22PaleyBandEightHighOrigin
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

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Positive eight-by-eight masks of row majority seven and column majority five. -/
@[expose] def direct (q : C22ProjectiveRoot) : Finset Masks :=
  (positiveSites q 8 8).filter fun T => majority T.1 = 7 ∧ majority T.2 = 5

variable {q : C22ProjectiveRoot} {U V : Shore} {X M N : Keys} {A B : Signal} {y : F}

/-- The collision on U follows from a determinant obstruction, not
from reducing a chosen complex null vector. -/
theorem repeat_profile (hp : (U,V) ∈ direct q) :
    U.card = 8 ∧ V.card = 8 ∧ doubles U = 1 ∧ doubles V = 0 ∧
    (c22OrderedFourierMinor q U V).rank < U.card := by
  obtain ⟨h,hm,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨hu,hv⟩,hf,hl⟩ := membership.mp h
  change U.card = 8 at hu
  change V.card = 8 at hv
  change majority U = 7 at hm
  obtain ⟨_,ha,_⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  obtain ⟨hs,_,hd⟩ := split_numbers U
  rw [loss_sites] at hl
  dsimp only at hl
  have hv₀ : doubles V = 0 := by omega
  have hu₁ : doubles U ≠ 0 := by
    intro hu₀
    have hr := EqualLow.zero_full_rank q hu hv hu₀ hv₀
    omega
  exact ⟨hu,hv,by omega,hv₀,by omega⟩

/-- Seven major row keys with a repeated singleton and disjoint column blocks of five and three. -/
structure SplitData (U V : Shore) (X M N : Keys) (y : F) : Prop where
  rows : (keys U 0 = X ∧ keys U 1 = {y}) ∨ (keys U 1 = X ∧ keys U 0 = {y})
  columns : (keys V 0 = M ∧ keys V 1 = N) ∨ (keys V 1 = M ∧ keys V 0 = N)
  size : X.card = 7
  shared : y ∈ X
  length : (M ∪ N).card = 8
  signs : N.card = 3
  separate : Disjoint M N

private theorem arrange (v : ChannelsAt q X {y} (keys V 0) (keys V 1) A B)
    (hr : (keys U 0 = X ∧ keys U 1 = {y}) ∨ (keys U 1 = X ∧ keys U 0 = {y}))
    (hu : X.card = 7) (hy : y ∈ X) (hv : V.card = 8)
    (hd : doubles V = 0) (hm : majority V = 5) :
    ∃ M N, SplitData U V X M N y ∧ Circuit q (reflectKeys y (Xᶜ)) ((M ∪ N)ᶜ) N := by
  have ha := key_total V
  have hb := key_majority V
  have hl : (keys V 0 ∪ keys V 1).card = 8 := by
    have h := key_sizes V
    omega
  have he : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((key_inter V).trans hd))
  by_cases h : (keys V 1).card < (keys V 0).card
  · exact ⟨_,_,⟨hr,.inl ⟨rfl,rfl⟩,hu,hy,hl,by omega,he⟩,from_channels v hy hu hl he⟩
  · have hl' : (keys V 1 ∪ keys V 0).card = 8 := by rw [Finset.union_comm,hl]
    exact ⟨_,_,⟨hr,.inr ⟨rfl,rfl⟩,hu,hy,hl',by omega,he.symm⟩,
      from_channels (invert_signs v) hy hu hl' he.symm⟩

theorem strata (hp : (U,V) ∈ direct q) :
    ∃ X M N y, SplitData U V X M N y ∧
      Circuit q (reflectKeys y (Xᶜ)) ((M ∪ N)ᶜ) N := by
  obtain ⟨_,hm,hv'⟩ := Finset.mem_filter.mp hp
  change majority U = 7 at hm
  change majority V = 5 at hv'
  obtain ⟨hu,hv,hh,hd,hr⟩ := repeat_profile hp
  obtain ⟨A,B,w⟩ := physical_channels hr
  have h₀ := key_total U
  have h₁ := key_majority U
  have h₂ := key_inter U
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < (keys U 0 ∩ keys U 1).card by omega)
  obtain ⟨hx₀,hx₁⟩ := Finset.mem_inter.mp hx
  by_cases h : (keys U 0).card = 7
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (keys U 1).card = 1 by omega)
    rw [hy] at w hx₁
    have he := Finset.mem_singleton.mp hx₁
    obtain ⟨M,N,ha,hb⟩ := arrange (U := U) w (.inl ⟨rfl,hy⟩) h (he ▸ hx₀) hv hd hv'
    exact ⟨_,M,N,y,ha,hb⟩
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (keys U 0).card = 1 by omega)
    rw [hy] at w hx₀
    have he := Finset.mem_singleton.mp hx₀
    obtain ⟨M,N,ha,hb⟩ :=
      arrange (U := U) w.swap (.inr ⟨rfl,hy⟩) (by omega) (he ▸ hx₁) hv hd hv'
    exact ⟨_,M,N,y,ha,hb⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
