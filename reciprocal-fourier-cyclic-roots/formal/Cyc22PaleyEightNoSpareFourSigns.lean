module

import Cyc22PaleyEightNoSpareFullLine
import Cyc22SixPowerOrient
public import Cyc22PaleyEightNoSpareFourSharp

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_columns → switch_sign

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

/-- Signed equality of the prescribed zero sets, oriented by the
seven-key layer for now. -/
abbrev SharpPair (q : C22ProjectiveRoot) (C D : Keys) (A B : Signal) :=
  (∀ x, ft q (A+B) x = 0 ↔ x ∈ C) ∧ (∀ x, ft q (A-B) x = 0 ↔ x ∈ D)

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

theorem Chart.sharp_back (k : Chart)
    (h : SharpPair q (pullKeys k.col C) (pullKeys k.col D) (k.pull q A) (k.pull q B)) :
    SharpPair q C D A B := by
  constructor
  · intro l
    have e := h.1 (k.col.symm l)
    rw [← k.pull_sum,k.pull_ft,pull_mem,k.col.apply_symm_apply,
      mul_eq_zero,or_iff_right (capWave_ne _ _)] at e
    exact e
  intro l
  have e := h.2 (k.col.symm l)
  rw [← k.pull_diff,k.pull_ft,pull_mem,k.col.apply_symm_apply,
    mul_eq_zero,or_iff_right (capWave_ne _ _)] at e
  exact e

theorem Frame.sharp (f : Frame X Y C D) (w : ChannelsAt q X Y C D A B) :
    SharpPair q C D A B := by
  obtain ⟨k,n⟩ := f.normalize
  exact k.sharp_back (n.sharp (k.channel_iff.mpr w))

theorem Frame.sharp_reverse (f : Frame X Y D C) (w : ChannelsAt q X Y C D A B) :
    SharpPair q C D A B := by
  have a := f.sharp (switch_sign w)
  exact ⟨by simpa only [sub_neg_eq_add] using a.2,
    by simpa only [← sub_eq_add_neg] using a.1⟩

/-- No subtraction inside this slice: the proof uses the actual
signed equations at every key, even when the large layer is odd. -/
theorem live_slice {U V : Shore} (p : (U,V) ∈ positiveSites q 8 9)
    (m : majority U = 4) (c : majority V = 7) : (U,V) ∉ deleted := by
  obtain ⟨A,B,w⟩ := witness p
  obtain ⟨x,y⟩ := sizes p
  have r := key_total U
  have s := key_majority U
  have t := key_total V
  have b := key_majority V
  have e : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans (seven_columns_key p c).1))
  apply (any_solution p w).mpr
  by_cases z : (keys V 0).card = 7
  · have a : Frame (keys U 0) (keys U 1) (keys V 0) (keys V 1) :=
      ⟨by omega,by omega,e,z,by omega⟩
    exact a.sharp w
  have a : Frame (keys U 0) (keys U 1) (keys V 1) (keys V 0) :=
    ⟨by omega,by omega,e,by omega,by omega⟩
  exact a.sharp_reverse w

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
