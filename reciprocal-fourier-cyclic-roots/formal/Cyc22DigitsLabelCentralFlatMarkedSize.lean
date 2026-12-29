module

public import Cyc22DigitsLabelCentralFlatInsertTone
import Mathlib.Data.Finset.BooleanAlgebra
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

/-- Column mask with the prescribed orientation of bright and dark keys. -/
abbrev markedColumn (c : Bool) (u v : F) (N : Keys) := place c (bright v N) (dark u N)

/-- Cardinality bound from two through four on the key set. -/
structure InBand (u v : F) (N : Keys) : Prop extends Marks u v N where
  lower : 2 ≤ N.card
  upper : N.card ≤ 4

variable {N T Y : Keys} {u v : F}

theorem reverse_band (m : InBand u v N) : InBand v u N :=
  ⟨⟨m.apart.symm,m.vn,m.un⟩,m.lower,m.upper⟩

theorem marked_sizes (m : InBand u v N) :
    (bright v N).card = 10-N.card ∧ (dark u N).card = N.card+1 ∧
    (dark u N).card < (bright v N).card := by
  rw [bright,dark,Finset.card_compl,ZMod.card,Finset.card_insert_of_notMem m.vn,
    Finset.card_insert_of_notMem m.un]
  have hn := m.upper
  omega

theorem marked_data (c : Bool) (m : InBand u v N) :
    (markedColumn c u v N).card = 11 ∧
    bandMinority (markedColumn c u v N) = N.card+1 ∧
    doubles (markedColumn c u v N) = 1 := by
  obtain ⟨hc,hd,hl⟩ := marked_sizes m
  have h := place_data c hl.le
  rw [mark_inter m.toMarks,Finset.card_singleton,hc,hd] at h
  have hn := m.upper
  unfold markedColumn
  exact ⟨by omega,h.2⟩

theorem marked_fit (b c : Bool) (m : InBand u v N) (ht : T.card = 2) (hy : Y.card = 2) :
    Fits (pairedRow b T Y,markedColumn c u v N) := by
  obtain ⟨hu,hb⟩ := paired_data b ht hy
  obtain ⟨hv,he,hr⟩ := marked_data c m
  obtain ⟨ha,_,hu'⟩ := split_numbers (pairedRow b T Y)
  have hc := (split_numbers (markedColumn c u v N)).1
  have hn := m.lower
  change majority (pairedRow b T Y) + doubles (markedColumn c u v N) ≤
    (markedColumn c u v N).card ∧ doubles (pairedRow b T Y) + majority (markedColumn c u v N) ≤
      (markedColumn c u v N).card
  omega

theorem marked_gate (q : C22ProjectiveRoot) (b c : Bool) (m : InBand u v N)
    (ht : T.card = 2) (hy : Y.card = 2) :
    (pairedRow b T Y,markedColumn c u v N) ∈ sectorMasks q 1 ↔
      (c22OrderedFourierMinor q (pairedRow b T Y) (markedColumn c u v N)).rank = 10 := by
  obtain ⟨hu,hb⟩ := paired_data b ht hy
  obtain ⟨hv,he,hr⟩ := marked_data c m
  have hl := m.lower
  have hh := m.upper
  rw [sector_mem]
  refine ⟨fun h => h.1.2.2.2.2.2.2,fun h => ⟨⟨hu,hv,?_,?_,?_,?_,h⟩,?_⟩⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [sector,ite_eq_left hb,hr,ite_eq_right Nat.one_ne_zero]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
