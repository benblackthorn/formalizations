module

public import PSDirectionData
import PSPrefixIndependent
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Biased derivatives in a fixed block of coordinates. -/

public section
noncomputable section
open Classical
open scoped BigOperators
namespace PolynomialSums

variable {n k t h : ℕ}

private theorem coordinate_block (hn : k + t = n) :
    ∃ (U : Submodule F (V n)) (L : V k →ₗ[F] V n),
      Module.finrank F U = t ∧ (U.mkQ.comp L).ker = ⊥ ∧
      ∀ g : V n → ℝ, uniformMean g = 𝔼 y : U, 𝔼 x : V k, g (L x + y.val) := by
  subst n
  let T : (V k × V t) ≃ₗ[F] V (k + t) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin t) F F).symm.trans
      (LinearEquiv.funCongrLeft F F finSumFinEquiv.symm)
  let L := T.toLinearMap.comp (LinearMap.inl F (V k) (V t))
  let D := T.toLinearMap.comp (LinearMap.inr F (V k) (V t))
  have hD : Function.Injective D := T.injective.comp LinearMap.inr_injective
  refine ⟨D.range, L, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hD, Module.finrank_pi, Fintype.card_fin]
  · refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp hx
    exact congrArg Prod.fst (T.injective (show T (x, 0) = T (0, y) from hy.symm))
  · intro g
    rw [uniformMean, ← Fintype.expect_eq_sum_div_card]
    refine (Fintype.expect_equiv T.toEquiv (fun z => g (T z)) g fun _ => rfl).symm.trans ?_
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    let X := LinearEquiv.ofInjective D hD
    refine Finset.expect_equiv X.toEquiv (by simp) fun y _ => ?_
    refine Finset.expect_congr rfl fun x _ => ?_
    change g (T (x, y)) = g (T (x, 0) + T (0, y))
    simp [← map_add]

/-- By Cauchy–Schwarz over the second block, the squared mean is at most the
average correlation over shifts of the first block. -/
private theorem mean_sq_le_shifts {α : Type} [Fintype α] [Nonempty α] (G : V k → α → ℝ) :
    (𝔼 y, 𝔼 x, G x y) ^ 2 ≤ 𝔼 a, 𝔼 x, 𝔼 y, G (x + a) y * G x y := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, G x y) ^ 2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun y => 𝔼 x, G x y) (fun _ => 1)
    _ = 𝔼 y, 𝔼 x, 𝔼 a, G (x + a) y * G x y := by
      refine Finset.expect_congr rfl fun y _ => ?_
      rw [sq, Fintype.expect_mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      symm
      refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun a => ?_
      exact mul_comm (G (x + a) y) (G x y)
    _ = _ := by
      rw [Finset.expect_comm]
      symm
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..

private theorem independent_large_shifts {s : ℕ} (hh : 1 ≤ h) (hk : h + s ≤ k)
    (r : V k → ℝ) (hr : ∀ a, r a ≤ 1)
    (hmean : 2 * (1 / (2 : ℝ) ^ s) < 𝔼 a, r a) :
    ∃ a : Fin h → V k, LinearIndependent F a ∧ ∀ i, 1 / (2 : ℝ) ^ s < r (a i) := by
  let δ := 1 / (2 : ℝ) ^ s
  let A := Finset.univ.filter fun a => δ < r a
  have density : δ < (A.card : ℝ) / Fintype.card (V k) := by
    apply lt_of_add_lt_add_left (a := δ)
    rw [← two_mul]
    apply hmean.trans_le
    calc
      _ ≤ 𝔼 a, (δ + if δ < r a then (1 : ℝ) else 0) := by
        refine Finset.expect_le_expect fun a _ => ?_
        split
        · exact (hr a).trans (le_add_of_nonneg_left (one_div_pos.mpr (pow_pos zero_lt_two s)).le)
        · rename_i ha
          rw [add_zero]
          exact le_of_not_gt ha
      _ = _ := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
          Finset.sum_boole]
  have hcard : 2 ^ k < A.card * 2 ^ s := by
    unfold δ at density
    rw [div_lt_div_iff₀ (pow_pos zero_lt_two _) (Nat.cast_pos.mpr Fintype.card_pos),
      one_mul, show Fintype.card (V k) = 2 ^ k by simp] at density
    exact_mod_cast density
  have hsize : 2 ^ (h - 1) < A.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ s)
    rw [← pow_add]
    exact (Nat.pow_lt_pow_right (by decide) (by omega)).trans hcard
  obtain ⟨a, ha, hind⟩ := exists_independent_of_card_gt_pow A hsize
  exact ⟨a, hind, fun i => (Finset.mem_filter.mp (ha i)).2⟩

private theorem derivative_sign (u v w z : F) :
    bitSign (u + v) * bitSign (w + z) = bitSign (u + w + v + z) := by
  rw [add_right_comm u w v, add_assoc (u + v) w z]
  generalize u + v = a
  generalize w + z = b
  have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    simp [bitSign, show (1 : F) + 1 = 0 by decide]

/-- A biased completion gives independent shifts in a fixed coordinate block.
Each shift has a biased derivative on some translate of the complementary block. -/
theorem direction_block : DirectionBlock := by
  intro n t k h d b hn hh hk
  obtain ⟨U, L, hdim, hker, hsplit⟩ := coordinate_block hn
  refine ⟨U, L, hdim, ?_⟩
  intro f hf
  obtain ⟨p, hbias⟩ := hf
  let G (x : V k) (y : U) := bitSign (eval f (L x + y.val) + eval p (L x + y.val))
  let r (a : V k) := 𝔼 x, 𝔼 y, G (x + a) y * G x y
  have hr (a : V k) : r a ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    refine Finset.expect_le Finset.univ_nonempty fun y _ => ?_
    unfold G
    rw [derivative_sign, bitSign]
    split
    · exact le_rfl
    · exact neg_le_self zero_le_one
  have hmean : 2 * (1 / (2 : ℝ) ^ (2 * b + 1)) < 𝔼 a, r a := by
    rw [hsplit] at hbias
    have hs := (sq_lt_sq₀ (one_div_pos.mpr (pow_pos zero_lt_two _)).le (abs_nonneg _)).mpr hbias
    rw [sq_abs, div_pow, one_pow, ← pow_mul, Nat.mul_comm b 2] at hs
    rw [pow_succ, ← div_div, mul_div_cancel₀ _ two_ne_zero]
    exact hs.trans_le (mean_sq_le_shifts G)
  obtain ⟨a, hind, ha⟩ := independent_large_shifts hh hk r hr hmean
  refine ⟨a, hind.map' (U.mkQ.comp L) hker, fun i => ?_⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_lt_of_lt_expect Finset.univ_nonempty (ha i)
  refine ⟨L x, p, ?_⟩
  rw [uniformMean, ← Fintype.expect_eq_sum_div_card]
  apply lt_of_lt_of_le _ (le_abs_self _)
  simpa only [G, map_add, add_right_comm (L x) (L (a i)), derivative_sign] using hx

end PolynomialSums
