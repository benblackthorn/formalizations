module

public import PolynomialSums
import PSNonempty
import PSRare
import PSFurtherResults

/-! Degree-four interpolation for polynomials of degree at most five on an even-dimensional
binary cube. The failure exponent equals the entropy threshold k. The multiplier s = 2
allows corrections of rank at most 4k. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem grid_scale (C : ℕ) :
    ∃ k w : ℕ, 4 ≤ k ∧ 1 ≤ w ∧ C * 4 * w ≤ k ∧
      2 ^ (6 * 4) * (2 * (2 * k)) ≤ w ^ (4 - 1) ∧
      2 ^ (2 * 4) * 2 ≤ w ^ ((4 - 2) / 2) ∧
      2 ^ (2 * 4) * (2 + k) ≤ w ^ 4 := by
  let w := 2 ^ (6 * 4) * 4 + C * 4
  have hwidth : 2 ^ (6 * 4) * 4 ≤ w := Nat.le_add_right _ _
  have hw : 4 ≤ w := le_trans (by decide) hwidth
  have hk : 4 ≤ w ^ 2 := hw.trans (Nat.le_self_pow (by decide) _)
  have hsize : 2 ^ (6 * 4) * (2 * (2 * w ^ 2)) ≤ w ^ 3 := by
    rw [← Nat.mul_assoc 2 2, ← Nat.mul_assoc, pow_succ' w 2]
    exact Nat.mul_le_mul_right _ hwidth
  refine ⟨w ^ 2, w, hk, by omega, ?_, hsize, ?_, ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · rw [show (4 - 2) / 2 = 1 by decide, pow_one]
    exact le_trans (by decide) hwidth
  · exact (Nat.mul_le_mul (by decide : 2 ^ (2 * 4) ≤ 2 ^ (6 * 4)) (by omega)).trans
      (hsize.trans (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem uniform_half_entropy (k : ℕ) :
    ∃ p : Law (2 * k), (∀ x, p.mass x = ((2 : ℝ) ^ (2 * k))⁻¹) ∧ p.MinEntropyAtLeast k := by
  refine ⟨⟨fun _ => ((2 : ℝ) ^ (2 * k))⁻¹, fun _ => by positivity, ?_⟩, fun _ => rfl, ?_⟩
  · rw [Finset.sum_const, cube_size, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  · intro x
    exact (inv_mul_le_one₀ (by positivity : 0 < (2 : ℝ) ^ (2 * k))).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem full_grid_bounds {k : ℕ} {g : V (2 * k) → V (2 * k) → F}
    {f : Coeff (2 * k) 5} {p : Law (2 * k)} (hp : p.MinEntropyAtLeast k)
    (tests : WeightedSumTest k 4 g f ∧ GridAgreement k 4 g f) :
    let phase (x y : V (2 * k)) := eval f (x + y) + g x y
    let pairs : Finset (V (2 * k) × V (2 * k)) := Finset.univ ×ˢ Finset.univ
    weightedBias p p 1 1 phase ≤ 1 / (2 : ℝ) ^ 4 ∧
    32 * (pairs.filter (fun z => phase z.1 z.2 = 0)).card ≤ 17 * pairs.card := by
  intro phase pairs
  constructor
  · simpa only [phase, LinearMap.zero_apply, add_zero] using!
      tests.1 p p hp hp 1 1 unit_weight unit_weight 0
  have large : 2 ^ k ≤ (Finset.univ : Finset (V (2 * k))).card := by
    rw [cube_size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [phase, pairs, Finset.card_product, Nat.mul_assoc,
    LinearMap.zero_apply, add_zero] using!
    tests.2 _ _ large large 0

/-- With a fixed mask of one, add the dot product of the first k coordinates,
padded with zeros to length 4k. The bias is at most 1/16 and at most 17/32 of
all pairs give zero. -/
theorem grid_extraction_applied :
    ∃ k : ℕ, 4 ≤ k ∧
      Rare (fun f : Coeff (2 * k) 5 => ¬ RobustSumTest k 4 (4 * k) (fun _ _ => 1) f) k ∧
      ∃ f : Coeff (2 * k) 5, RobustSumTest k 4 (4 * k) (fun _ _ => 1) f ∧
        ∃ p : Law (2 * k), (∀ x, p.mass x = ((2 : ℝ) ^ (2 * k))⁻¹) ∧
          let first (x : V (2 * k)) (i : Fin (4 * k)) : F :=
            if h : i.val < k then x ⟨i.val, by omega⟩ else 0
          let phase (x y : V (2 * k)) := eval f (x + y) + (1 + first x ⬝ᵥ first y)
          let pairs : Finset (V (2 * k) × V (2 * k)) := Finset.univ ×ˢ Finset.univ
          weightedBias p p 1 1 phase ≤ 1 / (2 : ℝ) ^ 4 ∧
          32 * (pairs.filter (fun z => phase z.1 z.2 = 0)).card ≤ 17 * pairs.card := by
  obtain ⟨C, _, tail⟩ := grid_extraction
  obtain ⟨k, w, hk, hw, hscale, hsize, hfloor, htail⟩ := grid_scale C
  have hkpos : 1 ≤ k := by omega
  have rare := tail 4 5 (2 * k) k 4 k w 2 le_rfl (by decide) hkpos (by omega) (by decide)
    hw (by decide) hscale hsize hfloor ((Nat.mul_le_mul_left _ (Nat.le_add_left k 2)).trans htail)
    (fun _ _ => 1)
  obtain ⟨f, hf⟩ := exists_good_of_rare rare hkpos
  have good := not_not.mp hf
  obtain ⟨p, mass, hp⟩ := uniform_half_entropy k
  refine ⟨k, hk, rare, f, good, p, mass, ?_⟩
  intro first
  exact full_grid_bounds hp (good first first)

/-- After sampling the pair, use one input bit to select the coordinates where
the polynomials at the other input agree with their values at zero. Each parity
of this correction has rank at most one. The corrected sum of both bits vanishes
on at most 17/32 of all pairs before the row and column shifts. The joint error
after the shifts is at most 3/32 with either input revealed. -/
theorem grid_output_applied :
    ∃ k : ℕ, 4 ≤ k ∧
      let g (x y : V (2 * k)) : V 2 := ![x ⬝ᵥ y, 1]
      g 0 0 ≠ 0 ∧ Rare (fun f : Fin 2 → Coeff (2 * k) 5 => ¬ GridOutputTest k 4 (4 * k) g f) k ∧
      ∃ (f : Fin 2 → Coeff (2 * k) 5), GridOutputTest k 4 (4 * k) g f ∧
        ∃ (p : Law (2 * k)) (i : Fin (2 * k)), (∀ x, p.mass x = ((2 : ℝ) ^ (2 * k))⁻¹) ∧
          let agree (y : V (2 * k)) (j : Fin 2) : F := if eval (f j) y = eval (f j) 0 then 1 else 0
          let H (x y : V (2 * k)) : V 2 := x i • agree y
          let r (x : V (2 * k)) : V 2 := ![x i, 0]
          let s (y : V (2 * k)) : V 2 := ![0, y i]
          let out (x y : V (2 * k)) (j : Fin 2) : F :=
            eval (f j) (x + y) + (g x y j + H x y j) + r x j + s y j
          let phase (x y : V (2 * k)) :=
            eval (∑ j, f j) (x + y) + ((∑ j, g x y j) + ∑ j, H x y j)
          let pairs : Finset (V (2 * k) × V (2 * k)) := Finset.univ ×ˢ Finset.univ
          H 1 0 ≠ 0 ∧ r 0 ≠ r 1 ∧ s 0 ≠ s 1 ∧
          weightedBias p p 1 1 phase ≤ 1 / (2 : ℝ) ^ 4 ∧
          32 * (pairs.filter (fun z => phase z.1 z.2 = 0)).card ≤ 17 * pairs.card ∧
          jointTV p p out ≤ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) ∧
          jointTV p p (fun y x => out x y) ≤ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) := by
  obtain ⟨C, _, tail⟩ := grid_output
  obtain ⟨k, w, hk, hw, hscale, hsize, hfloor, htail⟩ := grid_scale C
  refine ⟨k, hk, ?_⟩
  intro g
  have hkpos : 1 ≤ k := by omega
  have rare := tail 4 5 (2 * k) k 4 2 k w 2 le_rfl (by decide) hkpos (by omega) (by decide)
    hw (by decide) hscale hsize hfloor htail g
  obtain ⟨f, hf⟩ := exists_good_of_rare rare hkpos
  have good := not_not.mp hf
  obtain ⟨p, mass, hp⟩ := uniform_half_entropy k
  let i : Fin (2 * k) := ⟨0, by omega⟩
  refine ⟨fun h => one_ne_zero (congrFun h 1), rare, f, good, p, i, mass, ?_⟩
  intro agree H r s out phase pairs
  have factor (a : V 2) (_ : a ≠ 0) :
      TableRankAtMost (4 * k) (fun x y => ∑ j, a j * H x y j) := by
    refine ⟨fun x => Pi.single ⟨0, by omega⟩ (x i), fun y _ => a ⬝ᵥ agree y, ?_⟩
    intro x y
    change a ⬝ᵥ (x i • agree y) = _
    rw [dotProduct_smul, smul_eq_mul, single_dotProduct]
  obtain ⟨U, W, parity⟩ := factor 1 one_ne_zero
  have bounds := full_grid_bounds hp (good.1 1 one_ne_zero U W)
  simp only [← parity, Pi.one_apply, one_mul, one_smul] at bounds
  refine ⟨?_, fun h => zero_ne_one (congrFun h 0), fun h => zero_ne_one (congrFun h 1),
    bounds.1, bounds.2, ?_⟩
  · intro h
    have hzero := congrFun h 0
    simp [H, agree] at hzero
  · simpa only [out, Pi.zero_apply, LinearMap.zero_apply, add_zero] using!
      good.2 p p hp hp H factor 0 r s

end PolynomialSums.Examples
