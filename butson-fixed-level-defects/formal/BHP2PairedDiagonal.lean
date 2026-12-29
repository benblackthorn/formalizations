module

public import BHT1LiteralIndex

import BHT1ActualIndex

public section

noncomputable section
namespace BHP2Finite
open Filter Topology
open Butson.TensorScale.Literal
open Butson.SheetMeasure.Physical (Balanced)

private theorem estimate {n k : ℕ} {x : ℝ} (hk : n < k)
    (h : dist x ((k : ℝ)⁻¹) < 1 / ((n : ℝ) + 1)) :
    dist x 0 < 2 / ((n : ℝ) + 1) := by
  have p : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have le : (n : ℝ) + 1 ≤ (k : ℝ) := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr hk
  have small : dist ((k : ℝ)⁻¹) 0 ≤ 1 / ((n : ℝ) + 1) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ← one_div]
    exact one_div_le_one_div_of_le p le
  calc
    _ ≤ dist x ((k : ℝ)⁻¹) + dist ((k : ℝ)⁻¹) 0 := dist_triangle _ _ _
    _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add_of_lt_of_le h small
    _ = _ := by rw [← add_div, one_add_one_eq_two]

private theorem shrink (x : ℕ → ℝ)
    (h : ∀ n, dist (x n) 0 < 2 / ((n : ℝ) + 1)) : Tendsto x atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε p
  obtain ⟨N, hp⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  refine (h n).trans ?_
  have step : (N : ℝ) ≤ (n : ℝ) + 1 :=
    le_trans (Nat.cast_le.mpr hn) (le_add_of_nonneg_right zero_le_one)
  have np : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  apply (div_lt_iff₀ np).mpr
  rw [mul_comm]
  exact (div_lt_iff₀ p).mp (hp.trans_le step)

/-- One seed choice followed by one common height for both literal ratios. -/
theorem diagonal {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    (I : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (H : ∀ i, Matrix (I i) (I i) ℂ)
    (ht : ∀ i, ∀ j k : I i, H i j k ^ q = 1)
    (hb : ∀ i, Balanced (H i)) (hn : ∀ i, 2 ≤ Fintype.card (I i))
    (a : ∀ i r : ℕ, Fin r → I i × I i)
    (large : ∀ n : ℕ, ∃ i : ℕ, n < (cyclic (H i) hz (ht i) (hb i)).index) :
    let X := fun i => full Complex.ofRealHom (pair (H i))
    let Y := fun i => full (Rat.castHom ℂ) (pair (H i))
    let X' := fun i => primed Complex.ofRealHom (pair (H i)) (a i)
    let Y' := fun i => primed (Rat.castHom ℂ) (pair (H i)) (a i)
    ∃ h r : ℕ → ℕ,
      (∀ n, n < (cyclic (H (h n)) hz (ht (h n)) (hb (h n))).index ∧
        n < r n ∧ 0 < X (h n) (r n) ∧ 0 < X' (h n) (r n)) ∧
      Tendsto (fun n => Y (h n) (r n) / X (h n) (r n)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => Y' (h n) (r n) / X' (h n) (r n)) atTop (𝓝 (0 : ℝ)) := by
  intro X Y X' Y'
  have step (n : ℕ) : ∃ t : ℕ × ℕ,
      (n < (cyclic (H t.1) hz (ht t.1) (hb t.1)).index ∧
        n < t.2 ∧ 0 < X t.1 t.2 ∧ 0 < X' t.1 t.2) ∧
      dist (Y t.1 t.2 / X t.1 t.2) 0 < 2 / ((n : ℝ) + 1) ∧
      dist (Y' t.1 t.2 / X' t.1 t.2) 0 < 2 / ((n : ℝ) + 1) := by
    obtain ⟨i, hi⟩ := large n
    have read := paired_bh (H i) hz (ht i) (hb i) (hn i) (a i)
    have eps : 0 < 1 / ((n : ℝ) + 1) :=
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    obtain ⟨p, hp⟩ := eventually_atTop.mp read.2.1
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp read.2.2.1 _ eps
    obtain ⟨t, ht'⟩ := Metric.tendsto_atTop.mp read.2.2.2.1 _ eps
    let r := max (max (n+1) p) (max s t)
    have left : max (n+1) p ≤ r := le_max_left _ _
    have right : max s t ≤ r := le_max_right _ _
    exact ⟨(i,r), ⟨hi, (le_max_left _ _).trans left, read.1 r,
        hp r ((le_max_right _ _).trans left)⟩,
      estimate hi (hs r ((le_max_left _ _).trans right)),
      estimate hi (ht' r ((le_max_right _ _).trans right))⟩
  let pick := fun n => Classical.choose (step n)
  have hit := fun n => Classical.choose_spec (step n)
  refine ⟨fun n => (pick n).1, fun n => (pick n).2, fun n => (hit n).1, ?_, ?_⟩
  · exact shrink _ (fun n => (hit n).2.1)
  · exact shrink _ (fun n => (hit n).2.2)

end BHP2Finite
