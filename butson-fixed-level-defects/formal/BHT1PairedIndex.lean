module

public import BHT1IndexCut
public import BHT1ClaimCoefficients
public import BHC5OrdinaryTrace
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import BHT1IndexMass
import BHT1HaarRatio

public section

/- Paired index limit and all-powers equivalence on one matrix action.
   C is a subgroup, not an independent copy of a compact group. -/
namespace Butson.TensorScale.Index

open Filter MeasureTheory
open scoped Topology
open Butson.SheetMeasure.Moments (ordinary fixed tensor mem_fixed)

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

theorem top_ranks (C : Subgroup G) (A : G →* Matrix ι ι ℂ) (top : C = ⊤)
    (r : ℕ) : ranks (A.comp C.subtype) r = ranks A r := by
  have eq : fixed ((tensor r).comp (A.comp C.subtype)) = fixed ((tensor r).comp A) := by
    apply Submodule.ext
    intro v
    rw [mem_fixed,mem_fixed]
    constructor
    · intro sub g
      exact sub ⟨g,by rw [top]; exact Subgroup.mem_top _⟩
    · intro all g
      exact all g.val
  unfold ranks ordinary
  rw [eq]

theorem unscale (A : G →* Matrix ι ι ℂ) {n : ℕ} (card : Fintype.card ι = n^2)
    (r : ℕ) : normalizedRank (pairAction A) r =
      ranks (pairAction A) r / (((n^2 : ℕ) : ℝ)^2)^r := by
  unfold normalizedRank ranks
  rw [Fintype.card_prod,card,Nat.cast_mul,pow_two ((n^2 : ℕ) : ℝ)]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (C : Subgroup G) [CompactSpace C] [BorelSpace C] [MeasurableMul C]
  (μC : Measure C) [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
  (μG : Measure G) [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]
  (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun x => A x i j)

include μC μG ca in
theorem paired_index {n : ℕ} (hn : 2 ≤ n) (card : Fintype.card ι = n^2)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ))
    (fixedVector : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (faithful : Function.Injective A) :
    IndexLaw C (n^2) (ranks (pairAction (A.comp C.subtype))) (ranks (pairAction A)) := by
  have hb : 2 < n^2 := by nlinarith
  let : Nonempty ι := Fintype.card_pos_iff.mp (by rw [card]; omega)
  let f := fun x => mass (traceValue A x)
  have cf : Continuous f := (continuous_pow 2).comp (trace_continuous A ca).norm
  have nn : ∀ x, 0 ≤ f x := fun _ => mass_nonneg _
  have pe := strict_peak A unit fixedVector faithful
  have one : f 1 = 1 := (pe 1).2.mpr rfl
  have strict : ∀ x, x ≠ 1 → f x < 1 := fun x hx =>
    lt_of_le_of_ne (pe x).1 (fun eq => hx ((pe x).2.mp eq))
  have central : ∀ x y, f (x*y) = f (y*x) := fun x y => congrArg mass (cyclic A x y)
  have small : ∀ i j, Continuous fun x : C => (A.comp C.subtype) x i j :=
    fun i j => (ca i j).comp continuous_subtypeVal
  have t := haar_ratio C μC f cf nn one central μG strict (offset_bounds C μC A ca unit)
  change Tendsto (fun r => paired μG (traceValue A) r /
    paired μC (traceValue (A.comp C.subtype)) r) atTop (𝓝 (μG.real (C : Set G))) at t
  rw [paired_rank μG A ca,paired_rank μC (A.comp C.subtype) small,index_mass C μG] at t
  have full : Tendsto (fun r => ranks (pairAction A) r /
      ranks (pairAction (A.comp C.subtype)) r) atTop (𝓝 ((C.index : ℝ)⁻¹)) := by
    refine t.congr' (Eventually.of_forall fun r => ?_)
    have pn : 0 < n := by omega
    have nz : (((n^2 : ℕ) : ℝ)^2)^r ≠ 0 := by positivity
    rw [unscale A card,unscale (A.comp C.subtype) card,div_div_div_cancel_right₀ nz]
  obtain ⟨k,hk,lower⟩ := lower_band C μC f cf nn one
    (a := 1/2) (by norm_num) (by norm_num)
  have low (r : ℕ) : k * (1/2)^r ≤
      ranks (pairAction (A.comp C.subtype)) r / (((n^2 : ℕ) : ℝ)^2)^r := by
    rw [← unscale (A.comp C.subtype) card,← paired_rank μC (A.comp C.subtype) small]
    change _ ≤ ∫ x : C, f (x : G)^r ∂μC
    simpa only [offset,mul_one] using lower r
  obtain ⟨live,anchor,cutLimit⟩ := band_dephase hb hk low full
  refine ⟨live,anchor,full,cutLimit,⟨all_forces C full (Eventually.of_forall live),?_⟩⟩
  intro top r _
  exact top_ranks C (pairAction A) top r

end Butson.TensorScale.Index
