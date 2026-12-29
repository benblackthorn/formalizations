module

import Cyc22BandMassTransport
public import Cyc22PaleyBandEightSectorGeometry
public import Cyc22PaleyBandEightTieMajority
public import Cyc22BandEight64FullSignedCount
public import Cyc22BandEight54Count
public import Cyc22SquareFullWeight
public import Cyc22SquareFullCounts
import Cyc22PaleyBandEightLoss
import Cyc22SquareNullity
import Cyc22SquareSortedRank
import Cyc22SquareFullSplit
import Cyc22SquareTransfer
import Cyc22LiteralResidualTransposeRank
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Rank

public section

/-! The literal width-eight mass at the same primitive root. The remaining
six-five input is its actual directed positive-site cardinality, not a
signed subtotal. No other width or contact-isolation count enters. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight
namespace NativeFourSector

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.WeightReadback
  renaming site_nonneg → loss_nonnegative

/-- A possible loss two in the original budget has majority pair (6,4)
or its reverse. The exact physical six-four sector excludes both. -/
theorem native_unit (q : C22ProjectiveRoot) {p : Masks}
    (hp : p ∈ positiveSites q 8 8) : loss q (sites p) = 1 := by
  rcases p with ⟨U,V⟩
  rcases (budget hp).2 with h | ⟨_,_,hn⟩
  · exact h
  · rcases hn with hn | hn
    · have hswap : (V,U) ∈ positiveSites q 8 8 := SectorJoin.reverse_gate hp
      have hrev : (V,U) ∈ NoHole64.FullSigned.sector q :=
        (NoHole64.FullSigned.mem_sector q V U).mpr ⟨hswap,hn.2.1,hn.1⟩
      have hr := (NoHole64.FullSigned.rank_unit q hrev).1
      obtain ⟨hu,_⟩ := mem_shape.mp (Finset.mem_filter.mp hp).1
      change U.card = 8 at hu
      rw [loss_sites]
      change (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1
      rw [hu,← c22OrderedFourierMinor_rank_swap q U V,hr]; decide
    · have hs : (U,V) ∈ NoHole64.FullSigned.sector q :=
        (NoHole64.FullSigned.mem_sector q U V).mpr ⟨hp,hn.2.1,hn.1⟩
      exact (NoHole64.FullSigned.rank_unit q hs).2

private theorem tied_zero (q : C22ProjectiveRoot) {p : Masks}
    (hp : p ∈ shape 8 8) : tiedLoss q p = 0 := by
  rcases p with ⟨U,V⟩
  unfold tiedLoss
  by_cases h : bandMinority U = bandMinority V
  · rw [ite_eq_left h]
    unfold trimmed
    by_cases hf : Fits (U,V)
    · rw [ite_eq_left hf]
      have hn : ¬ 0 < loss q (sites (U,V)) := by
        intro hl
        have hs : (U,V) ∈ positiveSites q 8 8 :=
          Finset.mem_filter.mpr ⟨hp,hf,hl⟩
        have hneq := (budget hs).1
        have ha := (split_numbers U).1
        have hb := (split_numbers V).1
        obtain ⟨hu,hv⟩ := mem_shape.mp hp
        change U.card = 8 at hu
        change V.card = 8 at hv
        apply hneq
        change majority U = majority V
        omega
      exact le_antisymm (le_of_not_gt hn) (loss_nonnegative q (U,V))
    · exact ite_eq_right hf
  · exact ite_eq_right h

/-- The positive filter discards only zero contributions among fitting
pairs in the literal width-eight shape. -/
private theorem trimmed_sum (q : C22ProjectiveRoot) :
    (∑ p ∈ shape 8 8, trimmed q p) =
      ∑ p ∈ positiveSites q 8 8, loss q (sites p) := by
  symm
  unfold positiveSites
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold trimmed
  by_cases hf : Fits p
  · by_cases hl : 0 < loss q (sites p)
    · simp [hl]
    · have hz : loss q (sites p) = 0 :=
        le_antisymm (le_of_not_gt hl) (loss_nonnegative q p)
      simp [hz]
  · simp [hf]

/-- Diagonal readback at width eight, without any assertion about the ties
or positive carriers at a different width. -/
theorem exact_band (q : C22ProjectiveRoot) :
    bandTotal 8 = ∑ p ∈ positiveSites q 8 8, loss q (sites p) := by
  have ht : (∑ p ∈ shape 8 8, tiedLoss q p) = 0 :=
    Finset.sum_eq_zero fun _ hp => tied_zero q hp
  have h := diagonal_read q 8
  rw [ht,zero_add] at h
  exact h.symm.trans (trimmed_sum q)

private theorem price (a c : ℕ) (ha : a ≤ 7) (hc : 4 ≤ c) :
    (if c < a then (1 : ℕ) else 0) =
      (if a = 7 ∧ c < 7 then 1 else 0) +
      (if a = 6 ∧ c = 5 then 1 else 0) +
      (if a = 6 ∧ c = 4 then 1 else 0) +
      (if a = 5 ∧ c = 4 then 1 else 0) := by
  by_cases h : c < a
  · have he : (a = 7 ∧ c < 7) ∨ (a = 6 ∧ c = 5) ∨
        (a = 6 ∧ c = 4) ∨ (a = 5 ∧ c = 4) := by omega
    rcases he with ⟨rfl,hc'⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [hc']
    all_goals decide
  · have h₁ : ¬ (a = 7 ∧ c < 7) := by omega
    have h₂ : ¬ (a = 6 ∧ c = 5) := by omega
    have h₃ : ¬ (a = 6 ∧ c = 4) := by omega
    have h₄ : ¬ (a = 5 ∧ c = 4) := by omega
    simp only [ite_eq_right h, ite_eq_right h₁, ite_eq_right h₂,
      ite_eq_right h₃, ite_eq_right h₄, Nat.add_zero]

/-- Exactly the original directed (6,5) filter is left as a hypothesis. -/
@[expose] def SixFiveInput (q : C22ProjectiveRoot) : Prop :=
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 6 ∧ majority T.2 = 5).card = 1645600

theorem first_order (q : C22ProjectiveRoot) (h65 : SixFiveInput q) :
    (∑ p ∈ positiveSites q 8 8, if majority p.2 < majority p.1 then (1 : ℕ) else 0) =
      5650700 := by
  have h : ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 6 ∧ majority T.2 = 5).card = 1645600 := h65
  calc
    _ = ∑ p ∈ positiveSites q 8 8,
          ((if majority p.1 = 7 ∧ majority p.2 < 7 then 1 else 0) +
          (if majority p.1 = 6 ∧ majority p.2 = 5 then 1 else 0) +
          (if majority p.1 = 6 ∧ majority p.2 = 4 then 1 else 0) +
          (if majority p.1 = 5 ∧ majority p.2 = 4 then 1 else 0) : ℕ) :=
      Finset.sum_congr rfl fun _ hp =>
        price _ _ (SectorJoin.bounds hp).1 (SectorJoin.bounds hp).2
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
        SevenFour.majority_seven q, h, NoHole64.FullSigned.sixFour q,
        FiveFour.fiveFour q]

theorem second_order (q : C22ProjectiveRoot) (h65 : SixFiveInput q) :
    (∑ p ∈ positiveSites q 8 8, if majority p.1 < majority p.2 then (1 : ℕ) else 0) =
      5650700 := by
  rw [← first_order q h65]
  refine Finset.sum_bij (fun p _ => p.swap) (fun _ hp => SectorJoin.reverse_gate hp)
    ?_ ?_ (fun _ _ => rfl)
  · intro A _ B _ e
    simpa using congrArg Prod.swap e
  · intro p hp
    exact ⟨p.swap,SectorJoin.reverse_gate hp,by simp⟩

theorem population (q : C22ProjectiveRoot) (h65 : SixFiveInput q) :
    (positiveSites q 8 8).card = 11301400 := by
  calc
    _ = ∑ _p ∈ positiveSites q 8 8, (1 : ℕ) := by simp
    _ = (∑ p ∈ positiveSites q 8 8, if majority p.2 < majority p.1 then (1 : ℕ) else 0) +
        (∑ p ∈ positiveSites q 8 8, if majority p.1 < majority p.2 then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hn := (budget hp).1
      split <;> split <;> omega
    _ = _ := by rw [first_order q h65,second_order q h65]

/-- Conditional only on the outstanding original six-five directed count.
The three other same-q counts are consumed from their actual proof roots. -/
theorem weighted (q : C22ProjectiveRoot) (h65 : SixFiveInput q) :
    bandTotal 8 = 11301400 := by
  rw [exact_band q]
  calc
    _ = ∑ _p ∈ positiveSites q 8 8, (1 : ℤ) :=
      Finset.sum_congr rfl fun _ hp => native_unit q hp
    _ = _ := by simp [population q h65]

end NativeFourSector
end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
