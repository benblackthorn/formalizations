module

public import PSApproxData
import PSRare
import PSUniformMean
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The cost of a mask after adding a uniform linear form. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {s n a m : ℕ}

private def nonconstantAffine (g : V s → F) : Prop :=
  ∃ A : V s →ᵃ[F] F, A.linear ≠ 0 ∧ ∀ w, A w = g w

private def affineCost (g : V s → F) : ℝ :=
  if nonconstantAffine g then 0 else 1

private theorem affineCost_add (g : V s → F) (c : F) :
    affineCost (fun w => g w + c) = affineCost g := by
  have iff : nonconstantAffine (fun w => g w + c) ↔ nonconstantAffine g := by
    constructor
    · rintro ⟨A, hA, h⟩
      refine ⟨A - AffineMap.const F (V s) c, by simpa using hA, fun w => ?_⟩
      change A w - c = g w
      rw [h, add_sub_cancel_right]
    · rintro ⟨A, hA, h⟩
      exact ⟨A + AffineMap.const F (V s) c, by simpa using hA, fun w => congrArg (· + c) (h w)⟩
  simp only [affineCost, iff]

private def sink (n : ℕ) (c : F) : Program n 0 where
  root := .inr c
  query := Fin.elim0
  branch := Fin.elim0
  forward v := Fin.elim0 v

/-- A nonzero slope gives one available query even after the affine correction. -/
private theorem last_query (graft : WeakPrefixGraft) (A : V s →ᵃ[F] F) (hA : A.linear ≠ 0)
    (U : Submodule F (V n)) (W : V n →ᵃ[F] V s) (L : V n →ᵃ[F] F)
    (lift : ∀ w, ∃ z ∈ U, W.linear z = w ∧ L.linear z = 0) :
    ∃ (k : ℕ) (P : Program n k), k ≤ 1 ∧ P.WeakOn U ∧ ∀ z, P.run z = A (W z) + L z := by
  let X : V n →ᵃ[F] V 1 := AffineMap.pi fun _ => A.comp W + L
  have available (x : V 1) : ∃ z ∈ U, X.linear z = x := by
    obtain ⟨w, hw⟩ := surjective_of_ne_zero_of_finrank_eq_one (K := F)
      (Module.finrank_self F) hA (x 0)
    obtain ⟨z, hz, hwz, hlz⟩ := lift w
    refine ⟨z, hz, ?_⟩
    funext i
    change A.linear (W.linear z) + L.linear z = x i
    rw [hwz, hlz, add_zero, hw, Fin.eq_zero i]
  obtain ⟨k, P, weak, run, size⟩ :=
    graft n 1 0 F U X available (fun x => x 0) (fun _ => 0) (sink n)
      (fun _ => ⟨fun v => Fin.elim0 v, le_rfl⟩)
  exact ⟨k, P, by simpa using size, weak, run⟩

private theorem maskCost_affine (graft : WeakPrefixGraft) (hs : 1 ≤ s) :
    MaskCost s affineCost := by
  refine ⟨?_, affineCost_add, ?_⟩
  · intro g
    unfold affineCost
    split <;> simp
  intro g n U W L lift
  by_cases hg : nonconstantAffine g
  · rw [affineCost, ite_eq_left hg]
    obtain ⟨A, hA, h⟩ := hg
    obtain ⟨k, P, size, weak, run⟩ := last_query graft A hA U W L lift
    refine ⟨k, P, ∅, size.trans_lt (one_lt_pow₀ (by decide) (Nat.ne_of_gt hs)), weak, ?_, ?_⟩
    · simp
    · exact fun z _ => by rw [run, h]
  · refine ⟨0, sink n 0, Finset.univ, Nat.pow_pos (by decide), fun v => Fin.elim0 v, ?_, ?_⟩
    · rw [cube_size, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), affineCost,
        ite_eq_right hg]
    · exact fun z hz => (hz (Finset.mem_univ _)).elim

private theorem eval_affine (f : Coeff s 1) :
    ∃ A : V s →ᵃ[F] F, ∀ w, A w = eval f w := by
  have affine (t : Term s 1) : ∃ A : V s →ᵃ[F] F, ∀ w, A w = mon w t.val := by
    rcases Nat.eq_zero_or_pos t.val.card with ht | ht
    · exact ⟨AffineMap.const F (V s) 1, fun w => by simp [mon, Finset.card_eq_zero.mp ht]⟩
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm t.property ht)
      refine ⟨AffineMap.proj i, fun w => ?_⟩
      change w i = mon w t.val
      simp [mon, hi]
  choose A hA using affine
  refine ⟨∑ t, f t • A t, fun w => ?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply, eval]
  exact Finset.sum_congr rfl fun t _ => congrArg (f t * ·) (hA t w)

/-- There is only one linear addition that can cancel the slope of an affine function. -/
private theorem affineCost_mean (f : Coeff s 1) :
    (uniformMean fun l : V s => affineCost (fun w => eval f w + l ⬝ᵥ w)) ≤
      1 / (2 : ℝ) ^ s := by
  obtain ⟨A, hA⟩ := eval_affine f
  let dual := dotProductEquiv F (Fin s)
  obtain ⟨u, hu⟩ := dual.surjective (-A.linear)
  unfold uniformMean
  rw [← Finset.card_univ, cube_size, Nat.cast_pow, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · unfold affineCost
    split <;> simp
  · intro l _ hl
    apply ite_eq_left
    refine ⟨A + (dual l).toAffineMap, ?_, fun w => congrArg (· + l ⬝ᵥ w) (hA w)⟩
    intro h
    exact hl (dual.injective ((add_eq_zero_iff_neg_eq.mp h).symm.trans hu.symm))

private def combineSlopes (T : (V a × V m) ≃ₗ[F] V (a + m)) :
    (V a × V m) ≃ₗ[F] V (a + m) :=
  ((dotProductEquiv F (Fin a)).prodCongr (dotProductEquiv F (Fin m))).trans <|
    (Module.dualProdDualEquivDual F (V a) (V m)).trans <|
      T.symm.dualMap.trans (dotProductEquiv F (Fin (a + m))).symm

private theorem combineSlopes_dot (T : (V a × V m) ≃ₗ[F] V (a + m))
    (u x : V a) (v w : V m) :
    combineSlopes T (u, v) ⬝ᵥ T (x, w) = u ⬝ᵥ x + v ⬝ᵥ w := by
  change dotProductEquiv F (Fin (a + m)) (combineSlopes T (u, v)) (T (x, w)) = _
  simp only [combineSlopes, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  rfl

section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

private theorem mean_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem mean_product (e : α × β ≃ γ) (f : γ → ℝ) :
    uniformMean f = uniformMean fun x => uniformMean fun y => f (e (x, y)) := by
  unfold uniformMean
  rw [← e.sum_comp f, ← Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, mul_comm, ← div_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

end

/-- For each positive degree and error exponent, one mask size and cost work for all
polynomials of that degree bound after a uniform linear addition. -/
theorem small_mask_cost : WeakPrefixGraft → MaskDegreeDrop → MaskCostStep → SmallMaskCost := by
  intro graft drop step D k hD hk
  induction D, hD using Nat.le_induction with
  | base => exact ⟨k, hk, affineCost, maskCost_affine graft hk, affineCost_mean⟩
  | succ D hD ih =>
    obtain ⟨m, hm, B, hB, small⟩ := ih
    obtain ⟨a, split⟩ := drop D m hD hm
    obtain ⟨C, hC, bound⟩ := step a m hm B hB
    refine ⟨a + m, hm.trans (Nat.le_add_left _ _), C, hC, fun f => ?_⟩
    obtain ⟨T, slices⟩ := split f
    refine (mean_mono fun l => bound T (fun z => eval f z + l ⬝ᵥ z)).trans ?_
    rw [mean_swap]
    apply mean_le
    intro x
    obtain ⟨p, hp⟩ := slices x
    rw [mean_product (combineSlopes T).toEquiv]
    apply mean_le
    intro u
    refine (mean_mono ?_).trans (small p)
    intro v
    change B (fun w => eval f (T (x, w)) + combineSlopes T (u, v) ⬝ᵥ T (x, w)) ≤ _
    rw [← hB.2.1 (fun w => eval p w + v ⬝ᵥ w) (u ⬝ᵥ x)]
    apply le_of_eq
    congr 1
    funext w
    rw [combineSlopes_dot, hp, add_comm (u ⬝ᵥ x), add_assoc]

end PolynomialSums
