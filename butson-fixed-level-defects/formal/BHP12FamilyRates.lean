module

public import BHP12FamilyOrbit
public import BHT11ShiftGram
public import BHP12CoupledGram
public import BHP3OrderedCells
public import BHC5OrdinaryTrace

import BHT1LetterRanks
import Mathlib.Topology.Algebra.Group.Defs
import BHP12TracePeak

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- Both fields on the same actual ordinary tensor power of the same
   D-free tuple. The only change from ShiftChart is column order. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Butson.FourierLetter Butson.SheetMeasure
open Butson.TensorScale.Literal.Bridge (holding both)
open Butson.DirectionLaw.Exceptional.PowerTrace (trace_limit)
open Modes.Quintic Filter Topology
open scoped ComplexConjugate

theorem ordered (π : Family 5) (i j : Axis 5) :
    board π i j =
      Butson.ShiftChart.seed (positive 5) π (fun _ _ => 0)
        i (switchColumn j) := by
  change tone (positive 5) (i.2*j.2+j.1*π j.2 i.1) =
    tone (positive 5) (i.2*j.2+π j.2 i.1*j.1+0)
  rw [add_zero,mul_comm j.1 (π j.2 i.1)]

theorem entries (π : Family 5) (i j : Axis 5) : board π i j ^ 5 = 1 :=
  phase_order (positive_primitive 5) (expo π i j)

theorem balanced (π : Family 5) : Physical.Balanced (board π) := by
  let H := Butson.ShiftChart.seed (positive 5) π (fun _ _ => 0)
  have hb : Physical.Balanced H :=
    Butson.ShiftChart.balanced (positive_primitive 5) π (fun _ _ => 0)
  constructor
  · intro i j
    simp only [ordered]
    exact hb.flat i (switchColumn j)
  · intro i k
    simp only [ordered]
    exact (Equiv.sum_comp switchColumn (fun j => H i j * conj (H k j))).trans (hb.rows i k)
  · intro i k
    simp only [ordered]
    trans if switchColumn i = switchColumn k then (Fintype.card (Axis 5) : ℂ) else 0
    · exact hb.cols (switchColumn i) (switchColumn k)
    · by_cases h : i=k
      · subst k
        simp
      · simp [h,switchColumn.injective.ne h]

/-- Full real tangent dimension of a quintic block seed's ordinary tensor power. -/
@[expose] def fullR (π : Family 5) (r : ℕ) : ℕ :=
  Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom (Moments.tensor r (board π)))

/-- Full rational tangent dimension of a quintic block seed's ordinary tensor power. -/
@[expose] def fullQ (π : Family 5) (r : ℕ) : ℕ :=
  Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) (Moments.tensor r (board π)))

theorem fields (π : Family 5) :
    Tendsto (fun r : ℕ => (fullR π r : ℝ) / (625:ℝ)^r) atTop (𝓝 (1 / (oneSize π : ℝ))) ∧
    Tendsto (fun r : ℕ => (fullQ π r : ℝ) / (625:ℝ)^r) atTop (𝓝 (1 / (allSize π : ℝ))) := by
  have h := fun r => (both (positive_primitive 5) (entries π) (balanced π) r).1
  have e : fullR π = fun r => Module.finrank ℂ (holding (part π) {1} r) := by
    funext r
    exact (h r).1
  have j : fullQ π = fun r => Module.finrank ℂ (holding (part π) Set.univ r) := by
    funext r
    exact (h r).2
  constructor
  · rw [e,(physical_sizes π).1]
    exact trace_limit (one_id π) (one_trace π)
  · rw [j,(physical_sizes π).2]
    exact trace_limit (all_id π) (all_trace π)

/-- Difference between the reciprocal cyclic and joint image sizes. -/
@[expose] def rate (π : Family 5) : ℝ := 1 / (oneSize π : ℝ) - 1 / (allSize π : ℝ)

theorem square (r : ℕ) : ((25:ℝ)^r)^2 = (625:ℝ)^r := by
  rw [← pow_mul,Nat.mul_comm r 2,pow_mul]; norm_num

theorem signed (π : Family 5) :
    Tendsto (fun r : ℕ => ((fullR π r : ℝ) - fullQ π r) / ((25:ℝ)^r)^2)
      atTop (𝓝 (rate π)) := by
  obtain ⟨e,j⟩ := fields π
  simpa only [square,sub_div,rate] using e.sub j

end Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
