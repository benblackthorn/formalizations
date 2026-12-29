module

public import BHFifthStatement

import BHFifthPhysical
import BHFifthMoments
import BHFifthAffine
import BHFifthChange
import BHFifthDistribution
import BHT11ShiftTowerRank
import BHT11ShiftTowerBare
import BHT11ShiftSectorSum

/-! The Fourier partner contributes the same lower-order term to each defect.
The coefficients in the leading terms are read from the uninflated physical ranks. -/

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

namespace Butson.Fifth.Partner

open Quintic Filter
open BHT11FifthGap (root)
open PrimeClock.FifthCount (total)
open BHP12Maximum.KeyFirst (indexed)
open scoped Topology

noncomputable section

private def sectors (π : Profile) (U : Set Fˣ) (t : F) : ℕ :=
  ∑ h : F, Module.finrank ℂ (ShiftChart.sector root π (fun _ _ => 0) U h t)

private theorem formula (π : Profile) (U : Set Fˣ) (hu : 1 ∈ U) (r : ℕ) :
    (total r (sectors π U) : ℝ) =
      ((sectors π U 0 : ℝ) - 20) * (5 ^ r) ^ 2 + 20 * 5 ^ r := by
  have hz : IsPrimitiveRoot root 5 := DirectionLaw.positive_primitive 5
  have e (t : F) (ht : t ≠ 0) : sectors π U 0 = sectors π U t + 25 := by
    have h := ShiftChart.sector_sum hz π (fun _ _ => 0) U hu t
    rw [ite_eq_right ht] at h
    exact h
  have h := e 1 (by decide)
  have flat (t : F) (ht : t ≠ 0) : sectors π U t = sectors π U 1 :=
    Nat.add_right_cancel ((e t ht).symm.trans h)
  rw [PrimeClock.FifthCount.profile r _ _ h flat, h]
  push_cast
  ring

/-- The exact leading and lower-order terms in the full defects for any seed. -/
theorem expanded (π : Profile) (r : ℕ) :
    ((inflated π r).1 : ℝ) = (R π 1 - 20) * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    ((inflated π r).2 : ℝ) = (S π 1 - 20) * (5 ^ r) ^ 2 + 20 * 5 ^ r := by
  have hz : IsPrimitiveRoot root 5 := DirectionLaw.positive_primitive 5
  let d := fun _ _ : F => (0 : F)
  have re := ShiftChart.Tower.real_total hz π d r
  have ra := ShiftChart.Tower.rational_total hz π d r
  have s := ShiftChart.Tower.real_seed hz π d
  have t := ShiftChart.Tower.rational_seed hz π d
  have a := (full Complex.ofRealHom π r).trans re
  have b := (full (Rat.castHom ℂ) π r).trans ra
  have e : R π 1 = (sectors π {1} 0 : ℝ) :=
    (seed π).1.trans (congrArg Nat.cast s.symm)
  have j : S π 1 = (sectors π Set.univ 0 : ℝ) :=
    (seed π).2.trans (congrArg Nat.cast t.symm)
  rw [e,j, ← formula π {1} (by simp), ← formula π Set.univ (Set.mem_univ _)]
  exact ⟨congrArg Nat.cast a, congrArg Nat.cast b⟩

private theorem forEither (π : Profile) (h : π = J ∨ π = inversion) (r : ℕ) :
    inflated π r = (93 * (5 ^ r) ^ 2 + 20 * 5 ^ r, 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r) := by
  have eq : R π 1 = R J 1 ∧ S π 1 = S J 1 := by
    rcases h with rfl | rfl
    · exact ⟨rfl,rfl⟩
    · exact Orbit.preserved inversion_related
  obtain ⟨a,b⟩ := expanded π r
  rw [eq.1, power_moments.2.1] at a
  rw [eq.2, power_moments.2.2.1] at b
  apply Prod.ext
  · norm_num at a
    exact_mod_cast a
  · norm_num at b
    exact_mod_cast b

private theorem limit :
    Tendsto (fun r : ℕ => (69 * ((5 : ℝ) ^ r) ^ 2 + 20 * 5 ^ r) /
      (93 * (5 ^ r) ^ 2 + 20 * 5 ^ r)) atTop (𝓝 (23 / 31)) := by
  have h : Tendsto (fun r : ℕ => (1/5 : ℝ) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have term := (tendsto_const_nhds (x := (20 : ℝ))).mul h
  have den := (tendsto_const_nhds (x := (93 : ℝ))).add term
  have num := (tendsto_const_nhds (x := (69 : ℝ))).add term
  have ratio := num.div den (by norm_num)
  rw [show (23 : ℝ)/31 = (69+20*0)/(93+20*0) by norm_num]
  apply ratio.congr
  intro r
  change (69 + 20*(1/5 : ℝ)^r)/(93 + 20*(1/5 : ℝ)^r) = _
  rw [div_pow,one_pow]
  field_simp

/-- The attained maximal gap for the Fourier partner, and the exact limiting share. -/
theorem fourier_partner : FourierPartner := by
  constructor
  · intro π r
    obtain ⟨a,b⟩ := expanded π r
    have h := (Arrangement.distribution.2.2.2.2.2.2.2.2 π).2
    rw [a,b]
    constructor
    · ring
    · have e := mul_le_mul_of_nonneg_right h (sq_nonneg ((5 : ℝ)^r))
      linarith
  · intro π h
    refine ⟨forEither π h,?_⟩
    apply limit.congr
    intro r
    rw [forEither π h]
    push_cast
    rfl

end

end Butson.Fifth.Partner
