module

public import PolynomialSums
import PSNonempty
import PSResults

/-! A three-bit cubic and two cubic outputs with a rank-one correction. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private def splitLevel : ℕ :=
  4 + 16 * ((parity_tail 2 le_rfl).choose + cubic_bias.choose +
    strong_cubic_output.choose + cubic_extraction.choose)

private def cubeDim : ℕ := 2 * splitLevel

private theorem level_large : 4 ≤ splitLevel := Nat.le_add_right _ _

private theorem level_pos : 1 ≤ splitLevel := le_trans (by decide : 1 ≤ 4) level_large

private theorem level_gap : splitLevel + 1 ≤ cubeDim := by
  unfold cubeDim
  have := level_pos
  omega

private theorem level_le_dim : splitLevel ≤ cubeDim := (Nat.le_succ _).trans level_gap

private theorem dim_pos : 1 ≤ cubeDim := level_pos.trans level_le_dim

private theorem dim_gt_one : 1 < cubeDim := (Nat.lt_succ_of_le level_pos).trans_le level_gap

private theorem bias_scale {C : ℕ} (h : 16 * C < splitLevel) :
    C * cubeDim * 4 ≤ (cubeDim - 1 - splitLevel) ^ 2 := by
  have gap : C * 4 * 4 ≤ cubeDim - 1 - splitLevel := by unfold cubeDim; omega
  have width : cubeDim ≤ 4 * (cubeDim - 1 - splitLevel) := by
    have := level_large
    unfold cubeDim
    omega
  rw [mul_right_comm, sq]
  refine (Nat.mul_le_mul_left _ width).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ gap

private theorem cubic_scale {C n : ℕ} (hn : 4 ≤ n) (h : C ≤ n) :
    C * (2 + 1) ≤ n ^ 3 := by
  rw [pow_succ]
  exact Nat.mul_le_mul (h.trans (Nat.le_self_pow (by decide) n)) (by omega)

private theorem nonsplitting_pair :
    ∃ f : Fin 2 → Coeff cubeDim 3, ¬ ParityBad splitLevel 0 f := by
  have hC : 2 * (parity_tail 2 le_rfl).choose ≤ splitLevel := by
    unfold splitLevel
    omega
  have hs : (parity_tail 2 le_rfl).choose * cubeDim ≤ splitLevel ^ 2 := by
    rw [cubeDim, ← mul_assoc, mul_comm _ 2, sq]
    exact Nat.mul_le_mul_right _ hC
  have tail := (parity_tail 2 le_rfl).choose_spec.2 cubeDim splitLevel 2 1
    level_pos level_le_dim hs (cubic_scale level_large (by omega)) 0
  exact exists_good_of_rare tail le_rfl

private theorem nonsplitting_parity {f : Fin 2 → Coeff cubeDim 3}
    (hf : ¬ ParityBad splitLevel 0 f) (a : V 2) (ha : a ≠ 0) :
    ¬ Splits splitLevel (fun x y => eval (∑ i, a i • f i) (x + y)) := by
  intro hs
  exact hf ⟨a, ha, by simpa using hs⟩

private def uniformLaw : Law cubeDim where
  mass _ := ((2 : ℝ) ^ cubeDim)⁻¹
  nonneg _ := inv_nonneg.mpr (pow_nonneg zero_le_two _)
  total := by
    simp [V, F, ZMod.card, mul_inv_cancel₀]

private theorem full_entropy : uniformLaw.MinEntropyAtLeast cubeDim := by
  intro x
  exact (inv_mul_cancel₀ (pow_ne_zero cubeDim (two_ne_zero : (2 : ℝ) ≠ 0))).le

private def first : Fin cubeDim := ⟨0, dim_pos⟩

private def second : Fin cubeDim := ⟨1, dim_gt_one⟩

private theorem distinct : first ≠ second := fun h => Nat.zero_ne_one (congrArg Fin.val h)

private def mask (x y : V cubeDim) : V 2 := (x first * x second) • ![y first, y second]

private theorem mask_rank (a : V 2) :
    TableRankAtMost (1 + 1) (fun x y => ∑ t, a t * mask x y t) := by
  refine ⟨fun x => Pi.single 0 (x first * x second),
    fun y _ => a ⬝ᵥ ![y first, y second], ?_⟩
  intro x y
  change a ⬝ᵥ ((x first * x second) • ![y first, y second]) = _
  rw [dotProduct_smul, smul_eq_mul, single_dotProduct]

private theorem sum_rank : TableRankAtMost (1 + 1) (fun x y => ∑ t, mask x y t) := by
  simpa only [Pi.one_apply, one_mul] using mask_rank 1

private theorem sum_nonzero : (∑ t, mask 1 (Pi.single first 1) t) = 1 := by
  simp [Fin.sum_univ_two, mask, Pi.single_eq_of_ne distinct.symm]

/-- Two cubics in dimension `2l` have no nonzero parity that splits at level `l`.
The ceiling gives `2 ≤ l.choose 3` at this level. -/
theorem parity_ceiling_applied :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ (f : Fin 2 → Coeff (2 * l) 3),
      ¬ ParityBad l 0 f ∧ 2 ≤ l.choose 3 := by
  obtain ⟨f, hf⟩ := nonsplitting_pair
  refine ⟨splitLevel, level_pos, f, hf, ?_⟩
  simpa using parity_ceiling 2 le_rfl cubeDim splitLevel 2 level_le_dim f hf

/-- The sum parity has bias below one sixteenth after two bits of
the first input select whether to add the corresponding bits of the second. -/
theorem cubic_bias_applied :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ (f : Fin 2 → Coeff (2 * l) 3), ¬ ParityBad l 0 f ∧
      ∃ (p : Law (2 * l)) (i j : Fin (2 * l)), i ≠ j ∧
        (∀ x, p.mass x = ((2 : ℝ) ^ (2 * l))⁻¹) ∧
        let H (x y : V (2 * l)) : V 2 := (x i * x j) • ![y i, y j]
        (∑ t, H 1 (Pi.single i 1) t) = 1 ∧
        weightedBias p p 1 1 (fun x y => eval (∑ t, f t) (x + y) + ∑ t, H x y t) <
          1 / (2 : ℝ) ^ 4 := by
  obtain ⟨f, hf⟩ := nonsplitting_pair
  refine ⟨splitLevel, level_pos, f, hf, uniformLaw, first, second, distinct, fun _ => rfl,
    sum_nonzero, ?_⟩
  have bound := cubic_bias.choose_spec.2 cubeDim cubeDim splitLevel 4 1
    dim_pos level_pos level_gap le_rfl (by decide)
    (bias_scale (by unfold splitLevel; omega)) (∑ t, f t)
    (by simpa only [Pi.one_apply, one_smul] using nonsplitting_parity hf 1 one_ne_zero)
    uniformLaw uniformLaw full_entropy full_entropy 1 1 unit_weight unit_weight
    (fun x y => ∑ t, mask x y t) sum_rank 0
  simpa only [LinearMap.zero_apply, add_zero] using! bound

/-- The product of all three bits has coefficient one in degree three.
Under the identity substitution, its sum table has rank at most six
after removing a row and a column function. -/
theorem cubic_ceiling_applied :
    ∃ (xyz : Term 3 3) (f : Coeff 3 3), xyz.val.card = 3 ∧
      f = Pi.single xyz 1 ∧ f xyz = 1 ∧
      ∃ (H : V 3 → V 3 → F) (r s : V 3 → F), TableRankAtMost 6 H ∧
        (fun x y => eval f (x + y)) = (fun x y => H x y + r x + s y) := by
  let xyz : Term 3 3 := ⟨Finset.univ, by simp⟩
  let f : Coeff 3 3 := Pi.single xyz 1
  obtain ⟨H, r, s, hrank, heq⟩ := cubic_ceiling 3 3 (AffineMap.id F (V 3)) f
  exact ⟨xyz, f, by simp [xyz], rfl, by simp [f], H, r, s, hrank,
    funext fun x => funext fun y => heq x y⟩

/-- The product of two bits gates the correction to both outputs. With either
uniform input revealed, the joint error is at most `3/32`. -/
theorem strong_cubic_output_applied :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ (f : Fin 2 → Coeff (2 * l) 3), ¬ ParityBad l 0 f ∧
      ∃ (p : Law (2 * l)) (i j : Fin (2 * l)), i ≠ j ∧
        (∀ x, p.mass x = ((2 : ℝ) ^ (2 * l))⁻¹) ∧
        let H (x y : V (2 * l)) : V 2 := (x i * x j) • ![y i, y j]
        let out (x y : V (2 * l)) (t : Fin 2) := eval (f t) (x + y) + H x y t
        (∑ t, H 1 (Pi.single i 1) t) = 1 ∧
        jointTV p p out ≤ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) ∧
        jointTV p p (fun y x => out x y) ≤ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) := by
  obtain ⟨f, hf⟩ := nonsplitting_pair
  refine ⟨splitLevel, level_pos, f, hf, uniformLaw, first, second, distinct, fun _ => rfl,
    sum_nonzero, ?_⟩
  have bound := strong_cubic_output.choose_spec.2 cubeDim cubeDim splitLevel 4 1 2
    dim_pos level_pos level_gap le_rfl (by decide)
    (bias_scale (by unfold splitLevel; omega)) f (nonsplitting_parity hf)
    uniformLaw uniformLaw full_entropy full_entropy mask (fun a _ => mask_rank a) 0 0 0
  simpa only [Pi.zero_apply, LinearMap.zero_apply, add_zero] using! bound

/-- At least half of the cubic pairs satisfy extraction at `b = 4` and `h = 1`.
With the rank-one correction, one pair gives bias below one sixteenth and both
joint errors at most `3/32`. -/
theorem cubic_extraction_applied :
    ∃ l : ℕ, 1 ≤ l ∧
      Rare (fun f : Fin 2 → Coeff (2 * l) 3 => ¬ Extracts (2 * l) 4 1 f) 1 ∧
      ∃ (f : Fin 2 → Coeff (2 * l) 3), Extracts (2 * l) 4 1 f ∧
        ∃ (p : Law (2 * l)) (i j : Fin (2 * l)), i ≠ j ∧
          (∀ x, p.mass x = ((2 : ℝ) ^ (2 * l))⁻¹) ∧
          let H (x y : V (2 * l)) : V 2 := (x i * x j) • ![y i, y j]
          let out (x y : V (2 * l)) (t : Fin 2) := eval (f t) (x + y) + H x y t
          (∑ t, H 1 (Pi.single i 1) t) = 1 ∧
          weightedBias p p 1 1 (fun x y => eval (∑ t, f t) (x + y) + ∑ t, H x y t) <
            1 / (2 : ℝ) ^ 4 ∧
          jointTV p p out ≤ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) ∧
          jointTV p p (fun y x => out x y) ≤ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) := by
  have hC : 16 * cubic_extraction.choose < splitLevel := by unfold splitLevel; omega
  have scale := (bias_scale hC).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
  have gap : splitLevel ≤ cubeDim - 1 := Nat.le_sub_of_add_le level_gap
  have rare := cubic_extraction.choose_spec.2 cubeDim cubeDim 4 1 2 1
    dim_gt_one le_rfl (by decide) scale
    (cubic_scale (level_large.trans gap) (by omega))
  obtain ⟨f, hf⟩ := exists_good_of_rare rare le_rfl
  have extracts := not_not.mp hf
  obtain ⟨bias, joint⟩ := extracts uniformLaw uniformLaw full_entropy full_entropy
  refine ⟨splitLevel, level_pos, rare, f, extracts, uniformLaw, first, second, distinct,
    fun _ => rfl, sum_nonzero, ?_⟩
  simpa only [Pi.one_apply, one_smul, Pi.zero_apply, LinearMap.zero_apply, add_zero] using!
    And.intro (bias 1 one_ne_zero 1 1 unit_weight unit_weight (fun x y => ∑ t, mask x y t)
      sum_rank 0) (joint mask (fun a _ => mask_rank a) 0 0 0)

end PolynomialSums.Examples
