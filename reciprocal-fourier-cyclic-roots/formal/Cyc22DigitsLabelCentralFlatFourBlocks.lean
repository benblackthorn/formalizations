module

public import Cyc22DigitsLabelCentralFlatPunctureFibre
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Four distinguished blocks from two diagonal halves and skew fibres. -/
abbrev fourBlocks : Finset Keys :=
  {diagonalHalf 1,diagonalHalf (-1),largeFibre 0 1,smallFibre 0 1}

variable {s t : F} {B : Keys}

theorem block_level (hb : B ∈ fourBlocks) (hs : s ∈ B) : fibreAt punctured s = B := by
  simp only [fourBlocks,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact half_level hs
  · exact half_level hs
  · exact skew_level (sub_ne_zero.mpr one_ne_zero) hs
  · exact skew_level (sub_ne_zero.mpr zero_ne_one) hs

theorem collision_block (h : Collision punctured s t) : fibreAt punctured s ∈ fourBlocks := by
  simp only [fourBlocks,Finset.mem_insert,Finset.mem_singleton]
  rcases puncture_cover h with hs|hs|hs|hs
  · exact .inl (half_level hs)
  · exact .inr (.inl (half_level hs))
  · exact .inr (.inr (.inl (skew_level (sub_ne_zero.mpr one_ne_zero) hs)))
  · exact .inr (.inr (.inr (skew_level (sub_ne_zero.mpr zero_ne_one) hs)))

theorem block_entry (h : Collision punctured s t) :
    ({s,t} : Keys) ∈ pairsOf (fibreAt punctured s) :=
  (in_pair h.apart _).mpr ⟨at_mem.mpr rfl,at_mem.mpr h.equal⟩

theorem on_block (hst : s ≠ t) (hb : B ∈ fourBlocks)
    (ht : ({s,t} : Keys) ∈ pairsOf B) : Collision punctured s t ∧ B = fibreAt punctured s := by
  obtain ⟨hs,ht'⟩ := (in_pair hst _).mp ht
  have he := block_level hb hs
  exact ⟨⟨punctured_band,hst,at_mem.mp (he.symm ▸ ht')⟩,he.symm⟩

theorem puncture_bin (h : Collision punctured s t) :
    readAt punctured s = ((fibreAt punctured s).card-2,0) := by
  classical
  rw [readAt,ite_eq_right (punctured_tones h.ordinary)]

theorem Follows.puncture_prices {f : ℕ × ℕ → ℤ} {g : Keys → ℤ} (h : Follows g punctured f)
    (T : Keys) (ht : T ∈ keyPairs) :
    g T = ∑ B ∈ fourBlocks, if T ∈ pairsOf B then f (B.card-2,0) else 0 := by
  obtain ⟨s,t,hst,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp ht)
  by_cases he : Collision punctured s t
  · rw [h.on_edge he,puncture_bin he,Finset.sum_eq_single_of_mem _ (collision_block he)]
    · rw [ite_eq_left (block_entry he)]
    · intro B hb hn
      exact ite_eq_right (fun ht => hn (on_block hst hb ht).2)
  · rw [h.off_edge hst he]
    symm
    apply Finset.sum_eq_zero
    exact fun B hb => ite_eq_right (fun ht => he (on_block hst hb ht).1)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
