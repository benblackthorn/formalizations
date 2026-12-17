module

public import PSApproxData
public import PSDifference
import PSEvalProofs
import Mathlib.Algebra.Field.ZMod

/-! A constant affine flat and degree reduction on all its translates. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Two parallel slices with the same truth table extend a constant flat by one direction. -/
private theorem exists_constant_flat (m : ℕ) :
    ∃ a : ℕ, ∀ g : V (a + m) → F,
      ∃ L : V m →ₗ[F] V (a + m), Function.Injective L ∧
        ∃ (z : V (a + m)) (c : F), ∀ w, g (L w + z) = c := by
  induction m with
  | zero =>
    refine ⟨0, fun g => ⟨LinearMap.id, Function.injective_id, 0, g 0, fun w => ?_⟩⟩
    exact congrArg g (funext fun i => Fin.elim0 i)
  | succ m ih =>
    obtain ⟨a, hflat⟩ := ih
    let b := 2 ^ (a + m)
    refine ⟨a + b, fun g => ?_⟩
    let join : (V (a + m) × V (b + 1)) ≃ₗ[F] V (a + b + (m + 1)) :=
      LinearEquiv.ofFinrankEq _ _ (by
        simp [V, Module.finrank_prod, Nat.add_assoc, Nat.add_left_comm])
    let table (y : V (b + 1)) (u : V (a + m)) := g (join (u, y))
    have more : Fintype.card (V (a + m) → F) < Fintype.card (V (b + 1)) := by
      simp only [V, F, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
    obtain ⟨y, y', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt table more
    obtain ⟨L, hL, z, c, hc⟩ := hflat (table y)
    let split : V (m + 1) ≃ₗ[F] V m × F :=
      LinearEquiv.ofFinrankEq _ _ (by simp [V, Module.finrank_prod])
    let line := LinearMap.toSpanSingleton F _ (y' - y)
    let extend := join.toLinearMap.comp ((L.prodMap line).comp split.toLinearMap)
    refine ⟨extend, ?_, join (z, y), c, fun w => ?_⟩
    · have hline : Function.Injective line := smul_left_injective F (sub_ne_zero.mpr hne.symm)
      exact join.injective.comp ((hL.prodMap hline).comp split.injective)
    · change g (join (L (split w).1, (split w).2 • (y' - y)) + join (z, y)) = c
      rw [← map_add, Prod.mk_add_mk]
      have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
      rcases binary (split w).2 with h | h
      · rw [h, zero_smul, zero_add]
        exact hc _
      · rw [h, one_smul, sub_add_cancel]
        exact (congrFun heq _).symm.trans (hc _)

private theorem eval_on_parallel_flat {n m D : ℕ} (drop : EvalShiftDrop)
    (f : Coeff n (D + 1)) (L : V m →ₗ[F] V n) (z : V n) (c : F)
    (hc : ∀ w, eval f (L w + z) = c) (y : V n) :
    ∃ p : Coeff m D, ∀ w, eval p w = eval f (y + L w) := by
  obtain ⟨p, hp⟩ := drop n D f (y - z)
  obtain ⟨q, hq⟩ := exists_eval_comp_affine p (L.toAffineMap + AffineMap.const F (V m) z)
  let unit : Term m D := ⟨∅, Nat.zero_le D⟩
  refine ⟨q + Pi.single unit c, fun w => ?_⟩
  calc
    _ = eval q w + c := by
      simp [eval, add_mul, Finset.sum_add_distrib, Pi.single_apply, unit, mon]
    _ = eval p (L w + z) + c := congrArg (· + c) (hq w)
    _ = eval f (y + L w) := by
      rw [hp, hc, add_assoc (L w) z, add_sub_cancel, add_comm (L w) y, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]

/-- A constant affine flat supplies a common direction space on which every translate
has degree at most D, by taking a first difference from the constant flat. -/
theorem mask_degree_drop : EvalShiftDrop → MaskDegreeDrop := by
  intro drop D m _ _
  obtain ⟨a, hflat⟩ := exists_constant_flat m
  refine ⟨a, fun f => ?_⟩
  obtain ⟨L, hL, z, c, hc⟩ := hflat (eval f)
  obtain ⟨U, hU⟩ := L.range.exists_isCompl
  let prefixMap : V a ≃ₗ[F] U := LinearEquiv.ofFinrankEq _ _ (by
    have hdim := Submodule.finrank_add_eq_of_isCompl hU.symm
    rw [LinearMap.finrank_range_of_inj hL] at hdim
    simp only [V, Module.finrank_pi, Fintype.card_fin] at hdim ⊢
    exact (Nat.add_right_cancel hdim).symm)
  let coords := prefixMap.prodCongr (LinearEquiv.ofInjective L hL)
  refine ⟨coords.trans (U.prodEquivOfIsCompl L.range hU.symm), fun x => ?_⟩
  exact eval_on_parallel_flat drop f L z c hc (prefixMap x)

end PolynomialSums
