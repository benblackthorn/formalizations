module

public import WalshRank

import WSign
import WSolution

/-! # Concrete applications of finite sampling, two-outcome laws, and coin fixing -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

private def sampleArr (b : Bool) : Bridge.PhaseMat (Word 1) :=
  fun x y => if b then (walsh x y : ℂ) / 2 else -((walsh x y : ℂ) / 2)

private theorem sampleArr_mean (x y : Word 1) :
    (∑ b : Bool, sampleArr b x y) / (Fintype.card Bool : ℂ) = 0 := by
  simp [sampleArr]

private theorem sampleArr_mass2 (b : Bool) : Bridge.mass2 (sampleArr b) = 1 := by
  have hterm (x y : Word 1) : ‖sampleArr b x y‖ ^ 2 = (1 / 4 : ℝ) := by
    have hw := walsh_sign x y
    cases b <;> rcases hw with h | h <;> norm_num [sampleArr, h]
  simp only [Bridge.mass2, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- Some pair of draws with replacement from opposite unit-energy one-bit Walsh arrays
has a sample mean with squared error at most one half from the zero mean. -/
theorem sampling_applied :
    let X : (Bool → Bridge.PhaseMat (Word 1)) := fun b x y =>
      if b then (walsh x y : ℂ) / 2 else -((walsh x y : ℂ) / 2)
    let Y : Bridge.PhaseMat (Word 1) := 0
    ∃ (r : Fin 2 → Bool), Bridge.mass2 ((2 : ℂ)⁻¹ • (∑ i, X (r i)) - Y) ≤ 1 / 2 := by
  intro X Y
  simpa only [Nat.cast_ofNat] using
    WalshRank.Verified.sampling (Word 1) Bool X Y 1
      sampleArr_mean (fun b => (sampleArr_mass2 b).le) 2 (by decide)

private def pairTable : Table 2 :=
  fun x y => (if x 0 = 0 then 1 else -1) * (if y 0 = 0 then 1 else -1)

private def pairWeight : Bool → ℝ :=
  fun b => if b then 3 / 4 else 1 / 4

private def pairMatrix : Bool → CM 2 :=
  fun b => if b then liftTable pairTable else -liftTable pairTable

private def pairMeasure : MeasureTheory.Measure Bool :=
  ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac false

private theorem pairTable_sign (x y : Word 2) : pairTable x y = 1 ∨ pairTable x y = -1 := by
  unfold pairTable
  by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;> simp [hx, hy]

private theorem pairTable_neg_ne (x y : Word 2) :
    -(pairTable x y : ℂ) ≠ (pairTable x y : ℂ) := by
  rcases pairTable_sign x y with h | h <;> norm_num [h]

private theorem pairWeight_nonneg (b : Bool) : 0 ≤ pairWeight b := by
  cases b <;> norm_num [pairWeight]

private theorem pairMatrix_rank (b : Bool) : (pairMatrix b).rank ≤ 1 := by
  let u : Word 2 → ℂ := fun x => if x 0 = 0 then 1 else -1
  let v : Word 2 → ℂ := fun y => if y 0 = 0 then 1 else -1
  have heq : pairMatrix b = Matrix.vecMulVec (if b then u else -u) v := by
    ext x y
    cases b <;> by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;>
      simp [pairMatrix, liftTable, pairTable, Matrix.vecMulVec, u, v, hx, hy]
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

private theorem pairMeasure_prob : MeasureTheory.IsProbabilityMeasure pairMeasure := by
  refine ⟨?_⟩
  simp only [pairMeasure, add_apply, smul_apply, smul_eq_mul,
    MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem pairMatrix_errSet (x y : Word 2) :
    {b : Bool | pairMatrix b x y ≠ (pairTable x y : ℂ)} = {false} := by
  ext b
  cases b <;> simp [pairMatrix, liftTable, pairTable_neg_ne x y]

private theorem pairMeasure_real_singleton (b : Bool) : pairMeasure.real {b} = pairWeight b := by
  have hmeas : pairMeasure {b} = ENNReal.ofReal (pairWeight b) := by
    cases b <;>
      simp [pairMeasure, pairWeight,
        MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [MeasureTheory.measureReal_def, hmeas, ENNReal.toReal_ofReal (pairWeight_nonneg b)]

/-- A two-outcome probability space putting masses 3/4 and 1/4 on a rank-one sign table on
two bits and its negative yields probabilistic rank at most one at error one quarter. -/
theorem pair_law_applied :
    let f : Table 2 := fun x y =>
      (if x 0 = 0 then 1 else -1) * (if y 0 = 0 then 1 else -1)
    PRank f 1 (1 / 4) := by
  refine WalshRank.Verified.law 2 1 pairTable (1 / 4) Bool pairMeasure pairMatrix
    pairMeasure_prob pairMatrix_rank (fun _ _ => MeasurableSet.of_discrete) ?_
  intro x y
  rw [pairMatrix_errSet x y, pairMeasure_real_singleton false]
  rfl

/-- Fixing an outcome in the two-possibility law with masses 3/4 on F and 1/4 on -F yields
a positive-weight matrix of rank at most one differing on at most a quarter of the entries. -/
theorem pair_fix_applied :
    let f : Table 2 := fun x y =>
      (if x 0 = 0 then 1 else -1) * (if y 0 = 0 then 1 else -1)
    let p : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4
    let M : Bool → CM 2 := fun b => if b then liftTable f else -liftTable f
    ∃ b : Bool, 0 < p b ∧ (M b).rank ≤ 1 ∧ Sparse (changes (liftTable f) (M b)) 2 2 := by
  intro f p M
  have hsum : (∑ b : Bool, pairWeight b) = 1 := by
    norm_num [pairWeight, Fintype.sum_bool]
  have herr (x y : Word 2) :
      (∑ b : Bool, if pairMatrix b x y = (pairTable x y : ℂ) then 0 else pairWeight b) ≤
        ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hfalse : pairMatrix false x y ≠ (pairTable x y : ℂ) := by
      simpa [pairMatrix, liftTable] using pairTable_neg_ne x y
    simp only [Fintype.sum_bool, hfalse, ite_false]
    simp only [pairMatrix, pairWeight, liftTable, ite_true, Matrix.of_apply]
    norm_num
  simpa only [Nat.cast_ofNat] using
    WalshRank.Verified.fix 2 1 2 f Bool (inferInstance : Fintype Bool)
      p M pairWeight_nonneg hsum pairMatrix_rank herr

end WalshRank.Examples
