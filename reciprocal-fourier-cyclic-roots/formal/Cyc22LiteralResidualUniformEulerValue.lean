module

public import Cyc22LiteralResidualEulerReindex
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum

public section

/-! Only the universal uniform part of the actual C22 Euler sum. Group the 44-label powerset by
cardinality, reduce to a scalar alternating binomial prefix through 21, and take two alternating
prefixes. The uniform Euler term is negative and its outer-beta contribution is positive. No
actual Fourier ranks, residual signed value, census, geometry, or Lean run. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private def c22AltChoose (N m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * (Nat.choose N m : ℤ)

private def c22WeightedChoose (N k m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((k : ℤ) - (m : ℤ)) * (Nat.choose N m : ℤ)

private theorem c22AltChoose_prefix (N k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), c22AltChoose (N + 1) m) = c22AltChoose N k :=
  Int.alternating_sum_range_choose_eq_choose (n := N) (m := k)

private theorem c22WeightedChoose_succ (N k m : ℕ) :
    c22WeightedChoose N (k + 1) m = c22WeightedChoose N k m + c22AltChoose N m := by
  simp only [c22WeightedChoose, c22AltChoose, Nat.cast_add, Nat.cast_one]
  ring

private theorem c22WeightedChoose_diag (N k : ℕ) :
    c22WeightedChoose N (k + 1) k = c22AltChoose N k := by
  simp only [c22WeightedChoose, c22AltChoose, Nat.cast_add, Nat.cast_one]
  ring

private theorem c22WeightedChoose_prefix (N k : ℕ) :
    (∑ m ∈ Finset.range k, c22WeightedChoose (N + 2) k m) =
      ∑ m ∈ Finset.range k, c22AltChoose (N + 1) m := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ = (∑ m ∈ Finset.range k, c22WeightedChoose (N + 2) (k + 1) m) +
            c22WeightedChoose (N + 2) (k + 1) k :=
          Finset.sum_range_succ (c22WeightedChoose (N + 2) (k + 1)) k
        _ = (∑ m ∈ Finset.range k, (c22WeightedChoose (N + 2) k m + c22AltChoose (N + 2) m)) +
            c22AltChoose (N + 2) k := by
          rw [c22WeightedChoose_diag]
          exact congrArg (fun s : ℤ => s + c22AltChoose (N + 2) k)
            (Finset.sum_congr rfl (fun m _ => c22WeightedChoose_succ (N + 2) k m))
        _ = (∑ m ∈ Finset.range k, c22WeightedChoose (N + 2) k m) +
            (∑ m ∈ Finset.range (k + 1), c22AltChoose (N + 2) m) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_succ (c22AltChoose (N + 2)) k, add_assoc]
        _ = (∑ m ∈ Finset.range k, c22AltChoose (N + 1) m) + c22AltChoose (N + 1) k := by
          rw [ih, c22AltChoose_prefix (N + 1) k]
        _ = _ := (Finset.sum_range_succ (c22AltChoose (N + 1)) k).symm

/-- Scalar identity for arbitrary label count N+2 and cutoff k+1. -/
theorem c22UniformWeightedBinomial_eq_signed_choose (N k : ℕ) :
    (∑ m ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ m * (((k + 1 : ℕ) : ℤ) - (m : ℤ)) * (Nat.choose (N + 2) m : ℤ)) =
      (-1 : ℤ) ^ k * (Nat.choose N k : ℤ) :=
  (c22WeightedChoose_prefix N (k + 1)).trans (c22AltChoose_prefix N k)

private def c22UniformLabelWeight (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((22 : ℤ) - ((min 22 m : ℕ) : ℤ))

private theorem c22LiteralResidualUniform_eq_labelled :
    (∑ p : C22OrderedSiteMasks, c22LiteralResidualUniformEulerTerm p) =
      ∑ E : Finset FourierTag22, c22UniformLabelWeight E.card := by
  symm
  apply Fintype.sum_equiv c22LabelResidualMaskEquiv
  intro E
  let I := E.toLeft
  let J := E.toRight
  have hCard : E.card = I.card + J.card := (Finset.card_toLeft_add_card_toRight (u := E)).symm
  change c22UniformLabelWeight E.card = c22LiteralResidualUniformEulerTerm (J, Iᶜ)
  rw [c22UniformLabelWeight, c22LiteralResidualUniformEulerTerm, hCard,
    c22_selectedEulerSign_eq_residualEulerSign I J,
    c22_selectedUniformCorank_eq_residualUniformCorank I J]

private theorem c22UniformLabelled_eq_cardinality_sum :
    (∑ E : Finset FourierTag22, c22UniformLabelWeight E.card) =
      ∑ m ∈ Finset.range 45, Nat.choose 44 m • c22UniformLabelWeight m := by
  have hCard : (Finset.univ : Finset FourierTag22).card = 44 := by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  calc
    _ = ∑ E ∈ (Finset.univ : Finset FourierTag22).powerset, c22UniformLabelWeight E.card := by
      rw [Finset.powerset_univ]
    _ = ∑ m ∈ Finset.range ((Finset.univ : Finset FourierTag22).card + 1),
        Nat.choose (Finset.univ : Finset FourierTag22).card m • c22UniformLabelWeight m := by
      rw [Finset.sum_powerset]
      simp only [Finset.sum_powersetCard]
    _ = _ := by rw [hCard]

private theorem c22UniformLabelWeight_ge (m : ℕ) (h : 22 ≤ m) : c22UniformLabelWeight m = 0 := by
  simp [c22UniformLabelWeight, min_eq_left h]

theorem c22LiteralResidualUniformEulerTerm_sum_eq_signed_choose :
    (∑ p : C22OrderedSiteMasks, c22LiteralResidualUniformEulerTerm p) =
      (-1 : ℤ) ^ 21 * (Nat.choose 42 21 : ℤ) := by
  calc
    _ = ∑ m ∈ Finset.range 45, Nat.choose 44 m • c22UniformLabelWeight m :=
      c22LiteralResidualUniform_eq_labelled.trans c22UniformLabelled_eq_cardinality_sum
    _ = ∑ m ∈ Finset.range 22, Nat.choose 44 m • c22UniformLabelWeight m := by
      symm
      refine Finset.sum_subset (Finset.range_mono (show 22 ≤ 45 by decide)) ?_
      intro m _ hm
      have hge : 22 ≤ m := le_of_not_gt (fun h => hm (Finset.mem_range.mpr h))
      rw [c22UniformLabelWeight_ge m hge, nsmul_zero]
    _ = ∑ m ∈ Finset.range 22, (-1 : ℤ) ^ m * ((22 : ℤ) - (m : ℤ)) * (Nat.choose 44 m : ℤ) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hlo : min 22 m = m := min_eq_right (Nat.le_of_lt (Finset.mem_range.mp hm))
      rw [nsmul_eq_mul, c22UniformLabelWeight, hlo]
      exact mul_comm _ _
    _ = _ := c22UniformWeightedBinomial_eq_signed_choose 42 21

private theorem c22Choose42_21_value : Nat.choose 42 21 = 538257874440 := by
  have hChoose : Nat.choose 42 21 * Nat.factorial 21 * Nat.factorial 21 = Nat.factorial 42 := by
    simpa only [show (42 : ℕ) - 21 = 21 by decide] using
      Nat.choose_mul_factorial_mul_factorial (by decide : 21 ≤ 42)
  have hNumeral : 538257874440 * Nat.factorial 21 * Nat.factorial 21 = Nat.factorial 42 := by
    norm_num [Nat.factorial]
  have hProduct : Nat.choose 42 21 * (Nat.factorial 21 * Nat.factorial 21) =
      538257874440 * (Nat.factorial 21 * Nat.factorial 21) := by
    simpa only [Nat.mul_assoc] using hChoose.trans hNumeral.symm
  exact Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos 21) (Nat.factorial_pos 21)) hProduct

theorem c22LiteralResidualUniformEulerTerm_sum_value :
    (∑ p : C22OrderedSiteMasks, c22LiteralResidualUniformEulerTerm p) = (-538257874440 : ℤ) := by
  rw [c22LiteralResidualUniformEulerTerm_sum_eq_signed_choose, c22Choose42_21_value]; norm_num

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
