module

public import Cyc22DigitsLabelCentralFlatQuadInstruments
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

open C22Digits.Center (sides cover)

variable {U V : Shore} {b₀ c₀ : Bool}

/-- Mask pair combining a paired row and a marked column. -/
abbrev numbered (b c : Bool) (y t : Quartet) (u v : F) (N : Keys) : Masks :=
  (pairedRow b (positions t) (positions y),markedColumn c u v N)

theorem six_labels (h : (U,V) ∈ sectorMasks q 6) :
    ∃ (b c : Bool) (y t : Quartet) (u v : F) (N : Keys),
      Separated y ∧ Separated t ∧ InBand u v N ∧ N.card = 4 ∧
      numbered b c y t u v N = (U,V) := by
  obtain ⟨hu,hb,⟨hv,he,hr⟩,_⟩ := six_gate.mp h
  obtain ⟨b,T,Y,ht,hy,hU⟩ := decode_four hu hb
  obtain ⟨y,hY,hy'⟩ := quartet hy
  obtain ⟨t,hT,ht'⟩ := quartet ht
  obtain ⟨C,D,hC,_,hd⟩ := sides V
  obtain ⟨hi,hw⟩ := cover hv hC
  obtain ⟨c,hV⟩ := place_exact hC
  have hl : ((C ∪ D)ᶜ).card = 1 := by rw [Finset.card_compl,ZMod.card]; omega
  obtain ⟨u,hu'⟩ := Finset.card_eq_one.mp (hi.trans hr)
  obtain ⟨v,hv'⟩ := Finset.card_eq_one.mp hl
  obtain ⟨m,h₃,h₄⟩ := mark_recover hu' hv'
  have hn : D.card = (D \ C).card + 1 :=
    (congrArg Finset.card h₄).trans (Finset.card_insert_of_notMem m.un)
  refine ⟨b,c,y,t,u,v,D \ C,hY,hT,⟨m,by omega,by omega⟩,by omega,?_⟩
  rw [numbered,markedColumn,ht',hy',hU,← h₃,← h₄,hV]

theorem six_channels (hy : Separated y) (ht : Separated t) (hm : InBand u v N)
    (hn : N.card = 4) :
    numbered b₀ c₀ y t u v N ∈ sectorMasks q 6 ↔
      ∃ A B, Border q u v N y t A B := by
  have hv := mark5 c₀ hm hn
  have hh := four_sites ht
  have hk := four_sites hy
  rw [numbered,six_fit b₀ hh hk hv,channels_iff (four_data b₀ hh hk).1 hv.1
    (band_fit b₀ hh hk hv) (place_sides b₀ (positions t)ᶜ (positions y))
    (place_sides c₀ (bright v N) (dark u N))]

theorem numbered_pressure (hy : Separated y) (ht : Separated t) (hm : InBand u v N)
    (hn : N.card = 4) (h : numbered b₀ c₀ y t u v N ∈ sectorMasks q 6) :
    NoPressure q u v N y t := by
  obtain ⟨A,B,w⟩ := (six_channels hy ht hm hn).mp h
  exact border_cut hy ht hm.toMarks w

/-- Two separated quartets satisfying the test at negative one and one. -/
abbrev Tested (q : C22ProjectiveRoot) (y t : Quartet) (N : Keys) :=
  Separated y ∧ Separated t ∧ NoPressure q (-1) 1 N y t

theorem Tested.zeros (w : Tested q y t N) (hn : n ≤ 3) :
    jet (auditWord (-1) 1 N y t (instrument t) (instrument y)) n = 0 :=
  four_jets w.2.2 (instrument_filter w.2.1) (instrument_filter w.1) hn

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
