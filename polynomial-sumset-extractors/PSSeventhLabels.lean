module

public import PolynomialSums

/-! Group the character sum by the correcting table's rank labels. The
off-diagonal term costs the total mass, with no factor for the number of labels. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Seventh

variable {n R : ℕ} {ι : Type} [Fintype ι]

private theorem sum_piece (p : Law n) (f : V n → ℂ) {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (he : ∑ x, ‖f x‖ ^ 2 ≤ a + b * m ^ 2) :
    ∑ x, p.mass x * ‖f x‖ ≤ Real.sqrt (a * ∑ x, p.mass x ^ 2) +
      Real.sqrt (b * ∑ x, p.mass x ^ 2) * m := by
  let c := ∑ x, p.mass x ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.mass (fun x => ‖f x‖)).trans
    (mul_le_mul_of_nonneg_left he hc)
  have hac : 0 ≤ a * c := mul_nonneg ha hc
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ?_
  change c * (a + b * m ^ 2) ≤ (Real.sqrt (a * c) + Real.sqrt (b * c) * m) ^ 2
  rw [add_sq, Real.sq_sqrt hac, mul_pow, Real.sq_sqrt hbc]
  have ht : 0 ≤ 2 * Real.sqrt (a * c) * (Real.sqrt (b * c) * m) := by positivity
  linarith only [ht]

private theorem sum_piece_roots (D : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ D i j)
    (B : ι → V R) {a : ℝ} (ha : 0 ≤ a) :
    (∑ b, Real.sqrt (a * ∑ i with B i = b, ∑ j with B j = b, D i j)) ≤
      Real.sqrt ((2 : ℝ) ^ R * a * ∑ i, ∑ j, D i j) := by
  let S := fun b => Finset.univ.filter fun i => B i = b
  let e := fun b => ∑ i ∈ S b, ∑ j ∈ S b, D i j
  have hn (b) : 0 ≤ e b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd i j
  have he : ∑ b, e b ≤ ∑ i, ∑ j, D i j := by
    conv_rhs => rw [← Finset.sum_fiberwise Finset.univ B (fun i => ∑ j, D i j)]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hd i j
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V R => (1 : ℝ))
    (fun b => Real.sqrt (a * e b))
  simp only [one_mul, one_pow, Real.sq_sqrt (mul_nonneg ha (hn _)), Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, F, ZMod.card, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, ← mul_assoc] at h
  exact Real.le_sqrt_of_sq_le (h.trans (mul_le_mul_of_nonneg_left he (by positivity)))

/-- Cauchy--Schwarz across labels applies only to the collision term. -/
theorem labelled_sum (p : Law n) (B : ι → V R)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (D : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ D i j)
    (f : V n → ι → ℂ) (u : V n → V R → ℂ) (hu : ∀ x b, ‖u x b‖ = 1)
    (he : ∀ S : Finset ι,
      (∑ x, ‖∑ i ∈ S, f x i‖ ^ 2) ≤
        (2 : ℝ) ^ n * (∑ i ∈ S, ∑ j ∈ S, D i j) +
        2 ^ (n / 2 + 2) * (∑ i ∈ S, w i) ^ 2) :
    ∑ x, p.mass x * ‖∑ i, f x i * u x (B i)‖ ≤
      Real.sqrt ((2 : ℝ) ^ (n + R) * (∑ x, p.mass x ^ 2) * ∑ i, ∑ j, D i j) +
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * ∑ x, p.mass x ^ 2) := by
  let S := fun b => Finset.univ.filter fun i => B i = b
  let c := ∑ x, p.mass x ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have row (x : V n) : ‖∑ i, f x i * u x (B i)‖ ≤ ∑ b, ‖∑ i ∈ S b, f x i‖ := by
    rw [← Finset.sum_fiberwise Finset.univ B (fun i => f x i * u x (B i))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have eq : (∑ i ∈ S b, f x i * u x (B i)) = (∑ i ∈ S b, f x i) * u x b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    exact le_of_eq (by rw [show (Finset.univ.filter fun i => B i = b) = S b from rfl,
      eq, Complex.norm_mul, hu, mul_one])
  calc
    _ ≤ ∑ x, ∑ b, p.mass x * ‖∑ i ∈ S b, f x i‖ := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row x) (p.nonneg x)
    _ = ∑ b, ∑ x, p.mass x * ‖∑ i ∈ S b, f x i‖ := Finset.sum_comm
    _ ≤ ∑ b, (Real.sqrt ((2 ^ n * c) * ∑ i ∈ S b, ∑ j ∈ S b, D i j) +
          Real.sqrt (2 ^ (n / 2 + 2) * c) * ∑ i ∈ S b, w i) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [mul_right_comm ((2 : ℝ) ^ n) c]
      exact sum_piece p (fun x => ∑ i ∈ S b, f x i)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => hd i j)) (by positivity)
        (Finset.sum_nonneg fun i _ => hw i) (he (S b))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ b, ∑ i ∈ S b, w i) = 1 from
        (Finset.sum_fiberwise Finset.univ B w).trans ht, mul_one]
      apply add_le_add_left
      rw [pow_add, mul_comm ((2 : ℝ) ^ n) (2 ^ R), mul_assoc _ _ (∑ x, p.mass x ^ 2)]
      exact sum_piece_roots D hd B (a := 2 ^ n * c) (by positivity)

end PolynomialSums.Seventh
