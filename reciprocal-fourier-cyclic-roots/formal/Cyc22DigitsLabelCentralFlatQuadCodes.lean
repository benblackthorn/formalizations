module

public import Cyc22DigitsLabelCentralFlatQuadFiveGate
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

/-- Four entries represented by a distinguished entry and a triple. -/
abbrev Four (R : Type*) := R × Vec R
/-- Four-entry word over the residue field. -/
abbrev Quartet := Four F
/-- Set containing the distinguished site and the other three positions. -/
abbrev positions (y : Quartet) : Keys := insert y.1 (Sites y.2)
/-- Distinctness of the triple and exclusion of the distinguished site from it. -/
abbrev Separated (y : Quartet) : Prop := y.1 ∉ Sites y.2 ∧ Clean y.2

theorem four_sites {y : Quartet} (hy : Separated y) : (positions y).card = 4 := by
  rw [positions,Finset.card_insert_of_notMem hy.1,three_keys hy.2]

theorem quartet {Y : Keys} (hy : Y.card = 4) : ∃ y, Separated y ∧ positions y = Y := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨t,ht,he⟩ := pack_three (show (Y.erase a).card = 3 by
    rw [Finset.card_erase_of_mem ha,hy])
  exact ⟨(a,t),⟨he.symm ▸ Finset.notMem_erase a Y,ht⟩,by
    change insert a (Sites t) = Y
    rw [he,Finset.insert_erase ha]⟩

theorem five_code {q : C22ProjectiveRoot} {U V : Shore} (hm : (U,V) ∈ sectorMasks q 5) :
    ∃ (y t : Quartet) (b : Bool), Separated y ∧ Separated t ∧
      pairedRow b (positions t) (positions y) = U ∧
      ∃! p : ColumnCode, physicalColumn p = V := by
  obtain ⟨X,Y,C,D,a,hX,hC,hx,hy,_,ht⟩ := five_palette hm
  obtain ⟨b,hb⟩ := place_exact hX
  obtain ⟨c,hc⟩ := place_exact hC
  obtain ⟨h₀,d,hd⟩ := palette_exact ht
  obtain ⟨y,hY,h₁⟩ := quartet hy
  obtain ⟨t,hT,h₂⟩ := quartet (show (Xᶜ).card = 4 by rw [Finset.card_compl,ZMod.card,hx])
  have hv : physicalColumn (c,centreKey D,d) = V := by
    change place c (palette (centreKey D) d)ᶜ (palette (centreKey D) d) = V
    rw [← hd,← h₀]
    exact hc
  exact ⟨y,t,b,hY,hT,by rw [pairedRow,h₂,h₁,compl_compl,hb],
    (c,centreKey D,d),hv,fun _ hs => physical_inj (hs.trans hv.symm)⟩

theorem four_data (b : Bool) {T Y : Keys} (ht : T.card = 4) (hy : Y.card = 4) :
    (pairedRow b T Y).card = 11 ∧ bandMinority (pairedRow b T Y) = 4 := by
  have hc : (Tᶜ).card = 7 := by rw [Finset.card_compl,ZMod.card,ht]
  obtain ⟨hu,hb,_⟩ := place_data b (show Y.card ≤ (Tᶜ).card by omega)
  rw [hy] at hu hb
  rw [hc] at hu
  exact ⟨hu,hb⟩

theorem four_fit (b : Bool) (p : ColumnCode) {T Y : Keys} (ht : T.card = 4)
    (hy : Y.card = 4) : Fits (pairedRow b T Y,physicalColumn p) := by
  obtain ⟨hu,hb⟩ := four_data b ht hy
  obtain ⟨hv,he,hr⟩ := physical_data p
  obtain ⟨ha,_,hu'⟩ := split_numbers (pairedRow b T Y)
  have hc := (split_numbers (physicalColumn p)).1
  change majority (pairedRow b T Y) + doubles (physicalColumn p) ≤ (physicalColumn p).card ∧
    doubles (pairedRow b T Y) + majority (physicalColumn p) ≤ (physicalColumn p).card
  omega

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
