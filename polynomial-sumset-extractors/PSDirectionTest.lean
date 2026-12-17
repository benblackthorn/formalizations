module

public import PolynomialSums
import PSRare
import PSUniformMean
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-! Directional bias bounds the number of large scores on parallel affine sections. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {α ι : Type} [Fintype ι]

private theorem mean_sum_rows (S : Finset α) (u : α → ι → ℝ) :
    (uniformMean fun i => ∑ x ∈ S, u x i) = ∑ x ∈ S, uniformMean (u x) := by
  unfold uniformMean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem sq_mean_le_mean_sq [Nonempty ι] (v : ι → ℝ) :
    uniformMean v ^ 2 ≤ uniformMean (fun i => v i ^ 2) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at cs
  have pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold uniformMean
  rw [div_pow]
  refine (div_le_div_of_nonneg_right cs (sq_nonneg _)).trans_eq ?_
  rw [sq, mul_div_mul_left _ _ pos.ne']

/-- Align the signs of the row means before applying Cauchy–Schwarz in the index. -/
private theorem squared_row_sum [Nonempty ι] (S : Finset α) (u : α → ι → ℝ) :
    (∑ x ∈ S, |uniformMean (u x)|) ^ 2 ≤
      ∑ x ∈ S, ∑ y ∈ S, |uniformMean fun i => u x i * u y i| := by
  let w (x : α) : ℝ := if 0 ≤ uniformMean (u x) then 1 else -1
  have aligned (x : α) : w x * uniformMean (u x) = |uniformMean (u x)| := by
    unfold w
    split
    · rw [one_mul, abs_of_nonneg ‹_›]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹_›)]
  have unit (x : α) : |w x| = 1 := by
    unfold w
    split <;> simp
  calc
    _ = (uniformMean fun i => ∑ x ∈ S, w x * u x i) ^ 2 := by
      simp only [mean_sum_rows, mean_mul_left, aligned]
    _ ≤ uniformMean (fun i => (∑ x ∈ S, w x * u x i) ^ 2) := sq_mean_le_mean_sq _
    _ ≤ _ := by
      simp only [sq, Finset.sum_mul_sum, mean_sum_rows]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      simp only [mul_mul_mul_comm (w x) _ (w y), mean_mul_left]
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_mul, unit, unit, one_mul, one_mul]

variable {a h n t b : ℕ}

/-- Every exceptional difference accounts for a whole, distinct coset in `E`. -/
private theorem exceptional_rows {U E : Submodule F (V n)} (ht : 1 ≤ t) (sub : U ≤ E)
    (dim : Module.finrank F E < 2 * t) (R : V a → V n) (Y : V t ≃ₗ[F] U)
    (inj : Function.Injective fun z : V a × V t => R z.1 + (Y z.2).val)
    (S : Finset (V a)) (x : V a) :
    2 * (S.filter fun y => R y - R x ∈ E).card ≤ 2 ^ t := by
  let B := S.filter fun y => R y - R x ∈ E
  let encode (p : ↥B × V t) : E :=
    ⟨R p.1.val + (Y p.2).val - R x, by
      rw [add_sub_right_comm]
      exact E.add_mem (Finset.mem_filter.mp p.1.property).2 (sub (Y p.2).property)⟩
  have injective : Function.Injective encode := by
    intro p q e
    have eq : R p.1.val + (Y p.2).val - R x = R q.1.val + (Y q.2).val - R x :=
      congrArg Subtype.val e
    have he : (p.1.val, p.2) = (q.1.val, q.2) := inj (sub_left_inj.mp eq)
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
  have count := Fintype.card_le_of_injective encode injective
  rw [Fintype.card_prod, Fintype.card_coe, ← Finset.card_univ (α := V t), cube_size,
    Module.card_eq_pow_finrank (K := F) (V := ↥E), ZMod.card] at count
  have few : B.card ≤ 2 ^ (t - 1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
    rw [← pow_add]
    exact count.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.mul_le_mul_left 2 few).trans_eq ?_
  rw [← pow_succ', Nat.sub_add_cancel ht]

private theorem mean_on_parallel_fiber {g : V h → V a →ᵃ[F] V t} (hg : UniformRows g)
    {U : Submodule F (V n)} (Y : V t ≃ₗ[F] U) (v : U → ℝ) :
    (uniformMean fun i => v (Y (g i 0))) = uniformMean v := by
  have fiber (y : V t) :
      (Fintype.card {i : V h // g i 0 = y} : ℝ) * Fintype.card U = Fintype.card (V h) := by
    have count := hg 0 y
    rw [Nat.card_eq_fintype_card] at count
    rw [← Fintype.card_congr Y.toEquiv, ← Finset.card_univ (α := V t), cube_size,
      ← Finset.card_univ (α := V h), cube_size]
    exact_mod_cast count
  unfold uniformMean
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [← Fintype.sum_fiberwise (fun i => g i 0), ← Equiv.sum_comp Y.toEquiv v,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have value (i : {i : V h // g i 0 = y}) : g i.val 0 = y := i.property
  simp only [value, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, LinearEquiv.coe_toEquiv]
  rw [mul_right_comm, fiber, mul_comm]

private theorem cancel_index_sign (s u v : F) :
    bitSign (s + u) * bitSign (s + v) = bitSign (v + u) := by
  have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases binary s with rfl | rfl <;> rcases binary u with rfl | rfl <;>
    rcases binary v with rfl | rfl <;> simp [bitSign, show (1 : F) + 1 = 0 by decide]

private theorem mean_sign_bound (v : ι → F) :
    |uniformMean fun i => bitSign (v i)| ≤ 1 := by
  have unit (i : ι) : |bitSign (v i)| = 1 := by
    unfold bitSign
    split <;> simp
  rw [uniformMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
    (Nat.cast_nonneg _)).trans ?_
  simp only [unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self_le_one _

private theorem correlation_sum (S : Finset α)
    (many : 2 ^ (t + 2 * b) ≤ S.card) (bad : α → Prop) [DecidablePred bad]
    (few : 2 * (S.filter bad).card ≤ 2 ^ t) (c : α → ℝ)
    (bounded : ∀ y, c y ≤ 1) (small : ∀ y, ¬bad y → c y ≤ 1 / 2 ^ (2 * b + 1)) :
    ∑ y ∈ S, c y ≤ S.card * (1 / (2 : ℝ) ^ b) ^ 2 := by
  have size : (S.filter bad).card * 2 ^ (2 * b + 1) ≤ S.card := by
    rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact (Nat.mul_le_mul_right _ few).trans (by rwa [← pow_add])
  have cost : ((S.filter bad).card : ℝ) ≤ S.card * (1 / (2 : ℝ) ^ (2 * b + 1)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos zero_lt_two _)]
    exact_mod_cast size
  calc
    _ ≤ ∑ y ∈ S, ((if bad y then 1 else 0) + 1 / (2 : ℝ) ^ (2 * b + 1)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      split
      · exact (bounded y).trans (le_add_of_nonneg_right (one_div_nonneg.mpr
          (pow_nonneg zero_le_two _)))
      · rw [zero_add]
        exact small y ‹_›
    _ = ((S.filter bad).card : ℝ) + S.card * (1 / (2 : ℝ) ^ (2 * b + 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ S.card * (1 / (2 : ℝ) ^ (2 * b + 1)) + S.card * (1 / (2 : ℝ) ^ (2 * b + 1)) :=
      add_le_add_left cost _
    _ = _ := by
      rw [← mul_add, ← two_mul, ← mul_div_assoc, pow_succ, div_pow, one_pow,
        ← pow_mul, Nat.mul_comm b 2, mul_comm ((2 : ℝ) ^ (2 * b)),
        mul_div_mul_left _ _ two_ne_zero]

private theorem few_large_rows [Fintype α] [Nonempty ι]
    (σ : ι → F) (u : α → ι → F) (bad : α → α → Prop)
    (few : ∀ (S : Finset α) x, 2 * (S.filter (bad x)).card ≤ 2 ^ t)
    (small : ∀ x y, ¬bad x y →
      |uniformMean fun i => bitSign (u y i + u x i)| ≤ 1 / (2 : ℝ) ^ (2 * b + 1)) :
    Nat.card {x : α // 1 / (2 : ℝ) ^ b < |uniformMean fun i => bitSign (σ i + u x i)|}
      < 2 ^ (t + 2 * b) := by
  let row (x : α) (i : ι) := bitSign (σ i + u x i)
  let S := Finset.univ.filter fun x => 1 / (2 : ℝ) ^ b < |uniformMean (row x)|
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change S.card < 2 ^ (t + 2 * b)
  by_contra! many
  have nonempty : S.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) many)
  have large : S.card * (1 / (2 : ℝ) ^ b) < ∑ x ∈ S, |uniformMean (row x)| := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty nonempty fun x hx => (Finset.mem_filter.mp hx).2
  have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card)
    (one_div_nonneg.mpr (pow_nonneg zero_le_two b))
  apply (pow_lt_pow_left₀ large nonneg (n := 2) (by decide)).not_ge
  refine (squared_row_sum S row).trans ?_
  simp only [row, cancel_index_sign]
  rw [mul_pow, sq, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  exact correlation_sum S many (bad x) (few S x) _ (fun y => mean_sign_bound _) (small x)

/-- Small directional bias away from the exceptional space controls every parallel
section test, uniformly over lower-degree perturbations. -/
theorem direction_test_of_parallel {d : ℕ} (ht : 1 ≤ t) (f : Coeff n (d + 1))
    (hf : GoodDirections t (2 * b + 1) f) (p : Coeff n d) :
    SectionTest true t (t + 2 * b) b (fun x => eval f x + eval p x) := by
  intro a h _ T g σ hg hpar
  let J := T.toLinearMap.comp (LinearMap.inr F (V a) (V t))
  have hJ : Function.Injective J := T.injective.comp LinearMap.inr_injective
  let U := J.range
  let Y : V t ≃ₗ[F] U := LinearEquiv.ofInjective J hJ
  have dim : Module.finrank F U = t := by
    rw [← Y.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨E, sub, edim, bias⟩ := hf U dim
  let L := (g 0).linear
  let R (x : V a) := T (x, L x)
  have coord (x : V a) (w : V t) : R x + (Y w).val = T (x, L x + w) := by
    change T (x, L x) + T (0, w) = _
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have inj : Function.Injective fun z : V a × V t => R z.1 + (Y z.2).val := by
    rintro ⟨x, u⟩ ⟨y, v⟩ e
    change R x + (Y u).val = R y + (Y v).val at e
    rw [coord, coord, T.injective.eq_iff, Prod.mk.injEq] at e
    obtain ⟨rfl, eq⟩ := e
    rw [add_left_cancel eq]
  have parallel (x : V a) (i : V h) : T (x, g i x) = R x + (Y (g i 0)).val := by
    rw [coord, congrFun (g i).decomp x, Pi.add_apply, hpar rfl i 0]
  let u (x : V a) (i : V h) := eval f (T (x, g i x)) + eval p (T (x, g i x))
  refine few_large_rows σ u (fun x y => R y - R x ∈ E)
    (exceptional_rows ht sub edim R Y inj) ?_
  intro x y hxy
  have shift (z : V n) : R x + z + (R y - R x) = R y + z := by
    rw [add_comm (R x) z, add_assoc, add_comm (R x), sub_add_cancel, add_comm]
  have bound := bias (R y - R x) hxy (R x) p
  rw [← mean_on_parallel_fiber hg Y] at bound
  refine le_trans (le_of_eq ?_) bound
  refine congrArg abs (congrArg uniformMean (funext fun i => ?_))
  dsimp only [u]
  rw [parallel, parallel, shift, add_add_add_comm, ← add_assoc]

/-- Lemma 7.3. A second moment reduces the parallel test to the directional bound. -/
theorem direction_test : DirectionTest :=
  fun _ _ _ _ ht _ => direction_test_of_parallel ht

end PolynomialSums
