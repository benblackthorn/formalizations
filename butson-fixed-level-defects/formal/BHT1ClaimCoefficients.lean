module

public import BHT1FamilyGauge

public section

/- The coefficient part of the index law only. C is a subgroup of G,
   not a second representation with independently chosen eigenvalues.
   The hypotheses below do not infer Lie dimensions, field descent
   or the finite-determinant envelope from a compiled paper instance. -/
namespace Butson.TensorScale

open MeasureTheory
open Butson.SheetMeasure.Moments (ordinary)

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Fixed-space dimension of the ordinary tensor action, viewed as a real number. -/
@[expose] noncomputable def ranks (A : G →* Matrix ι ι ℂ) (r : ℕ) : ℝ :=
  (ordinary A r : ℝ)

variable [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (C : Subgroup G) [CompactSpace C] [OpensMeasurableSpace C] [MeasurableMul C]
  (μC : Measure C) [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
  (μG : Measure G) [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]
  (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun g => A g i j)

include μC μG ca in
theorem coefficients {n c g : ℕ} (hn : 2 ≤ n) (card : Fintype.card ι = n^2)
    {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ∀ x, PhaseBound K (traceValue A x))
    (p : Law (half c) (normalizedRank (pairAction (A.comp C.subtype))) a)
    (q : Law (half g) (normalizedRank (pairAction A)) b) :
    Family (n^2) c g (ranks (pairAction (A.comp C.subtype))) (ranks (pairAction A)) (b/a) ∧
    Family n c g (ranks (A.comp C.subtype)) (ranks A) ((2 : ℝ)^delta c g * (b/a)) := by
  have small : ∀ i j, Continuous fun x : C => (A.comp C.subtype) x i j :=
    fun i j => (ca i j).comp continuous_subtypeVal
  have pc := ordinary_from_diagonal μC (A.comp C.subtype) small
    (K := K) (fun x => h x.val) p
  have pg := ordinary_from_diagonal μG A ca h q
  have pcard : Fintype.card (ι × ι) = (n^2)^2 := by rw [Fintype.card_prod,card]; ring
  have h2 : 2 ≤ n^2 := by nlinarith
  have ar : 0 < (2 : ℝ)^half c * a :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ha
  have br : 0 < (2 : ℝ)^half g * b :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hb
  constructor
  · exact family (c := c) (g := g) (X := ranks (pairAction (A.comp C.subtype)))
      (Y := ranks (pairAction A)) h2 pcard ha hb p q
  · have e : delta c g = half g - half c := sub_div _ _ _
    rw [e,Real.rpow_sub (by norm_num : (0 : ℝ) < 2),div_mul_div_comm]
    exact family (c := c) (g := g) (X := ranks (A.comp C.subtype))
      (Y := ranks A) hn card ar br pc pg

end Butson.TensorScale
