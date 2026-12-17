module

public import PSCutData
import PSRare

/-! The contribution of a single part of the cut to the signed sum. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n a r t h k : ℕ}

private theorem section_score_le_one (f : V n → F) (T : (V a × V t) ≃ₗ[F] V n)
    (g : V h → V a →ᵃ[F] V t) (σ : V h → F) (x : V a) :
    |sectionScore f T g σ x| ≤ 1 := by
  have pos : (0 : ℝ) < Fintype.card (V h) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sectionScore, uniformMean, abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have unit (c : F) : |bitSign c| = 1 := by
    unfold bitSign
    split <;> simp
  simp only [unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, le_refl]

private theorem exceptional_mean_le (score : V a × V r → ℝ) (ε : ℝ)
    (few : ∀ z, Nat.card {x : V a // ε < |score (x, z)|} < 2 ^ k) :
    (uniformMean fun p => if ε < |score p| then 1 else 0) ≤ 2 ^ k / (2 : ℝ) ^ a := by
  have row (z : V r) : (∑ x, if ε < |score (x, z)| then (1 : ℝ) else 0) ≤ 2 ^ k := by
    have count := (few z).le
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at count
    rw [Finset.sum_boole]
    exact_mod_cast count
  rw [uniformMean, Fintype.sum_prod_type_right]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => row z)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card (V a) : ℝ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr
      Fintype.card_pos.ne'), ← Finset.card_univ, cube_size, Nat.cast_pow, Nat.cast_two]

private theorem masked_mean_le (S : Finset (V a × V r)) (score : V a × V r → ℝ)
    {ε : ℝ} (nonneg : 0 ≤ ε) (bounded : ∀ p, |score p| ≤ 1)
    (few : ∀ z, Nat.card {x : V a // ε < |score (x, z)|} < 2 ^ k) :
    |uniformMean fun p => if p ∈ S then score p else 0| ≤
      ε * (uniformMean fun p => if p ∈ S then 1 else 0) + 2 ^ k / (2 : ℝ) ^ a := by
  refine le_trans ?_ (add_le_add_right (exceptional_mean_le score ε few) _)
  unfold uniformMean
  rw [abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ => ?_)) (Nat.cast_nonneg _)
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp, ite_eq_left hp, mul_one]
    split
    · exact (bounded p).trans (le_add_of_nonneg_left nonneg)
    · rw [add_zero]
      exact le_of_not_gt (by assumption)
  · rw [ite_eq_right hp, ite_eq_right hp, abs_zero, mul_zero, zero_add]
    exact ite_nonneg zero_le_one le_rfl

/-- On one cut part, the regular rows contribute at most the test threshold times
the size of the part. The remaining rows cost at most `2 ^ (k + t + m)` inputs. -/
theorem cut_part_bound : CutCoordinates → CutTransport → CutPartBound := by
  intro coordinates transport n m a t k b dim mode f test M out part
  obtain ⟨A, σ, rank, stable, closed, agree⟩ := part
  obtain ⟨r, T, L, Y, ker, onto, main⟩ := coordinates n m a t dim A rank
  obtain ⟨g, rows, law⟩ := transport (n + m) a r t mode A σ stable L Y ker onto
  let S := M.image L
  have mem (i : V (n + m)) : L i ∈ S ↔ i ∈ M := by
    refine ⟨fun hi => ?_, fun hi => Finset.mem_image_of_mem L hi⟩
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp hi
    apply closed j hj i
    rw [← ker, LinearMap.mem_ker, map_sub, eq, sub_self]
  have size : (Fintype.card (V (n + m)) : ℝ) = 2 ^ (n + m) := by
    rw [← Finset.card_univ, cube_size, Nat.cast_pow, Nat.cast_two]
  have masked (w : V a → V t → F → ℝ) :
      (∑ i ∈ M, w (L i).1 (Y i) (σ i)) / 2 ^ (n + m) =
        uniformMean fun p : V a × V r =>
          if p ∈ S then uniformMean (fun i => w p.1 (g p.2 i p.1) (σ i)) else 0 := by
    simpa only [uniformMean, mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_ite_irrel, Finset.sum_const_zero, ite_div, zero_div, size] using
      law (fun p y c => if p ∈ S then w p.1 y c else 0)
  have pos : (0 : ℝ) < 2 ^ (n + m) := pow_pos zero_lt_two _
  have mass : (M.card : ℝ) / 2 ^ (n + m) =
      uniformMean fun p => if p ∈ S then 1 else 0 := by
    simpa only [uniformMean, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      size, div_self pos.ne'] using masked (fun _ _ _ => 1)
  let score (p : V a × V r) := sectionScore f T (g p.2) σ p.1
  have signed : (∑ i ∈ M, bitSign (f (mainBits n m i) + out i)) / 2 ^ (n + m) =
      uniformMean fun p => if p ∈ S then score p else 0 := by
    refine Eq.trans ?_ (masked fun x y c => bitSign (c + f (T (x, y))))
    apply congrArg (· / (2 : ℝ) ^ (n + m))
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [main i, agree i hi, add_comm]
  have bound := masked_mean_le (k := k) S score
    (div_nonneg zero_le_one (pow_nonneg zero_le_two b))
    (fun p => section_score_le_one f T (g p.2) σ p.1)
    (fun z => test a (n + m) dim T (g z) σ (rows z).1 (rows z).2)
  have error : (2 : ℝ) ^ k / 2 ^ a * 2 ^ (n + m) = 2 ^ (k + t + m) := by
    rw [← dim, Nat.add_assoc, pow_add, ← mul_assoc,
      div_mul_cancel₀ _ (pow_pos zero_lt_two a).ne', ← pow_add, Nat.add_assoc]
  rw [← signed, ← mass, abs_div, abs_of_pos pos, div_le_iff₀ pos, ← mul_div_assoc,
    add_mul, div_mul_cancel₀ _ pos.ne', error] at bound
  exact bound

end PolynomialSums
