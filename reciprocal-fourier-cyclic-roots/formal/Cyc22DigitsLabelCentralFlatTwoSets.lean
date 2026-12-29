module

public import Cyc22DigitsLabelCentralFlatClasses
public import Mathlib.Data.Finset.Powerset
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

variable {s t y z : F}

theorem diagonal_bin (hyz : y ≠ z) (hd : s ∈ diagonalSites y z) :
    pairBin y z s = (2,1) := by
  classical
  rw [pairBin,diagonal_fibre hd,diagonal_size hyz,ite_eq_left (diag_mem.mp hd)]

theorem large_bin (hyz : y ≠ z) (hl : s ∈ largeFibre y z) :
    pairBin y z s = (1,0) := by
  classical
  have hf : fibre y z s = largeFibre y z := skew_fibre (sub_ne_zero.mpr hyz.symm) hl
  rw [pairBin,hf,large_size hyz,ite_eq_right (skew_mem.mp hl).2.2]

theorem small_bin (hyz : y ≠ z) (hs : s ∈ smallFibre y z) :
    pairBin y z s = (0,0) := by
  classical
  have hf : fibre y z s = smallFibre y z := skew_fibre (sub_ne_zero.mpr hyz) hs
  rw [pairBin,hf,small_size hyz,ite_eq_right (skew_mem.mp hs).2.2]

/-- Two-element subsets of a given key set. -/
abbrev pairsOf (S : Keys) : Finset Keys := Finset.powersetCard 2 S
/-- All unordered pairs of distinct field residues. -/
abbrev keyPairs : Finset Keys := pairsOf Finset.univ

theorem pairs_mem {T : Keys} : T ∈ keyPairs ↔ T.card = 2 := by
  rw [keyPairs,pairsOf,Finset.mem_powersetCard]
  exact and_iff_right (Finset.subset_univ _)

theorem pairs_card : keyPairs.card = 55 := by
  rw [keyPairs,pairsOf,Finset.card_powersetCard,Finset.card_univ,ZMod.card]
  decide

theorem in_pair (hst : s ≠ t) (S : Keys) :
    ({s,t} : Keys) ∈ pairsOf S ↔ s ∈ S ∧ t ∈ S := by
  rw [pairsOf,Finset.mem_powersetCard,Finset.card_pair hst,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact and_iff_left rfl

theorem pair_sum (S : Keys) (a : ℤ) :
    (∑ T ∈ keyPairs, if T ∈ pairsOf S then a else 0) = (S.card.choose 2 : ℤ) * a := by
  have he : keyPairs.filter (fun T => T ∈ pairsOf S) = pairsOf S := by
    ext T
    rw [Finset.mem_filter,pairs_mem]
    exact ⟨And.right,fun h => ⟨(Finset.mem_powersetCard.mp h).2,h⟩⟩
  rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,pairsOf,Finset.card_powersetCard]

/-- The domain includes nonsolutions; their contribution is
zero by the actual sector membership test. -/
@[expose] def slotPrice (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (m : Masks) : ℤ :=
  if m ∈ sectorMasks q 0 then taggedPrice q f w m else 0

open Classical in
theorem at_pair (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b : Bool)
    (p : ColumnCode) (hst : s ≠ t) (hyz : y ≠ z) :
    slotPrice q f w (pairedRow b {s,t} {y,z},physicalColumn p) =
      if same y z t s then f (pairBin y z s) else 0 := by
  classical
  rw [slotPrice]
  by_cases hs : same y z t s
  · rw [ite_eq_left ((ordered_iff q b p hst hyz).mpr hs),ite_eq_left hs,
      price_zero f w b p hst hyz hs]
  · rw [ite_eq_right (fun hm => hs ((ordered_iff q b p hst hyz).mp hm)),ite_eq_right hs]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
