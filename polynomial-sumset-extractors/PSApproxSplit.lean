module

public import PSApproxData
import PSRare
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod

/-! Independent mask directions and a choice of affine origin. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n s b : ℕ}

private theorem rare_relation (w : V s) (hw : w ≠ 0) :
    Rare (fun U : Fin s → V n => Fintype.linearCombination F U w = 0) n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hone : w i = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hi
  apply rare_translate (fun y : V n => Pi.single i y)
  intro U
  have hshift (y : V n) :
      Fintype.linearCombination F (U + Pi.single i y) w =
        Fintype.linearCombination F U w + y := by
    simp [Fintype.linearCombination_apply, Pi.single_apply, smul_add, Finset.sum_add_distrib,
      smul_ite, hone]
  simp only [Rare, hshift, ← neg_eq_iff_add_eq_zero, Nat.card_eq_fintype_card,
    Fintype.card_subtype_eq', one_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin, le_refl]

private theorem rare_dependent_columns (hs : s < n) :
    Rare (fun U : Fin s → V n => ¬ Function.Injective (Fintype.linearCombination F U)) 1 := by
  refine rare_cover (fun (w : {w : V s // w ≠ 0}) (U : Fin s → V n) =>
    Fintype.linearCombination F U w.val = 0) ?_ (fun w => rare_relation w.val w.property) ?_
  · intro U hU
    rw [injective_iff_map_eq_zero] at hU
    push Not at hU
    obtain ⟨w, hw, hne⟩ := hU
    exact ⟨⟨w, hne⟩, hw⟩
  · rw [Fintype.card_subtype_compl (fun w : V s => w = 0), Fintype.card_subtype_eq,
      ← Finset.card_univ, cube_size]
    apply le_of_lt
    calc
      _ < 2 ^ s * 2 ^ 1 :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by decide)
      _ ≤ 2 ^ n := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) hs

private theorem exists_low_cost {α : Type} [Fintype α] [Nonempty α]
    {P : α → Prop} (hP : Rare (fun x => ¬ P x) 1)
    {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) (h : uniformMean u ≤ 1 / (2 : ℝ) ^ (b + 1)) :
    ∃ x, P x ∧ u x ≤ 1 / (2 : ℝ) ^ b := by
  let S := Finset.univ.filter P
  have hsize : Fintype.card α ≤ S.card * 2 := by
    have htotal := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    rw [Finset.card_univ] at htotal
    rw [Rare, Nat.card_eq_fintype_card, Fintype.card_subtype, pow_one] at hP
    unfold S
    omega
  have hα : 0 < Fintype.card α := Fintype.card_pos
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum : ∑ x ∈ S, u x ≤ ∑ _x ∈ S, 1 / (2 : ℝ) ^ b := by
    calc
      _ ≤ ∑ x, u x := Finset.sum_le_univ_sum_of_nonneg hu
      _ ≤ 1 / (2 : ℝ) ^ (b + 1) * Fintype.card α := (div_le_iff₀ (by positivity)).mp h
      _ ≤ 1 / (2 : ℝ) ^ (b + 1) * (S.card * 2) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) 2, ← mul_assoc, pow_succ,
          ← div_div, div_mul_cancel₀ _ (by norm_num), mul_comm]
  obtain ⟨x, hx, hxu⟩ := Finset.exists_le_of_sum_le hS hsum
  exact ⟨x, (Finset.mem_filter.mp hx).2, hxu⟩

/-- Averaging over all origins preserves the mean for each translate separately. -/
private theorem choose_origin {α : Type} [Fintype α] [Nonempty α] (v : α → V n)
    (u : V n → ℝ) : ∃ a : V n, (uniformMean fun x => u (a + v x)) ≤ uniformMean u := by
  have htranslate (x : α) : ∑ a, u (a + v x) = ∑ a, u a :=
    Equiv.sum_comp (Equiv.addRight (v x)) u
  have hsum : (∑ a : V n, uniformMean fun x => u (a + v x)) =
      ∑ _a : V n, uniformMean u := by
    unfold uniformMean
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [htranslate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero),
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum.le
  exact ⟨a, ha⟩

private theorem split_of_injective {B : (V s → F) → ℝ} {f : V n → F}
    (L : V s →ₗ[F] V n) (hL : Function.Injective L)
    (hu : (uniformMean fun a : V n => B (fun w => f (a + L w))) ≤ 1 / (2 : ℝ) ^ b) :
    GoodMaskSplit b B f := by
  obtain ⟨K, hK⟩ := L.range.exists_isCompl
  let mask := LinearEquiv.ofInjective L hL
  have hdim : Module.finrank F (V (n - s)) = Module.finrank F K := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hK.symm
    rw [← mask.finrank_eq, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi,
      Fintype.card_fin] at hsum
    rw [Module.finrank_pi, Fintype.card_fin]
    exact Nat.sub_eq_of_eq_add hsum.symm
  let complement := LinearEquiv.ofFinrankEq _ _ hdim
  let split := (complement.prodCongr mask).trans (K.prodEquivOfIsCompl L.range hK.symm)
  obtain ⟨a, ha⟩ := choose_origin (fun x => (complement x : V n))
    (fun z => B (fun w => f (z + L w)))
  refine ⟨split.toAffineEquiv.trans (AffineEquiv.constVAdd F (V n) a), ?_⟩
  change (uniformMean fun x => B (fun w => f (a + ((complement x : V n) + L w)))) ≤ _
  simp only [← add_assoc]
  exact ha.trans hu

/-- A small mean over all affine masks gives parallel slices of small mean cost. -/
theorem mask_splitting : MaskSplitting := by
  intro n s b hs B f hB hmean
  let cost (U : Fin s → V n) :=
    uniformMean fun a : V n => B (fun w => f (a + Fintype.linearCombination F U w))
  have hcost (U : Fin s → V n) : 0 ≤ cost U :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hB _) (Nat.cast_nonneg _)
  obtain ⟨U, hU, hu⟩ := exists_low_cost (rare_dependent_columns hs) hcost hmean
  exact split_of_injective (Fintype.linearCombination F U) hU hu

end PolynomialSums
