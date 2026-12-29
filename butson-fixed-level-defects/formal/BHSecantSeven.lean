module

public import BHSecantSevenStatement

import BHTransposition
import BHSecantCounts

/-! For the order-seven example each cycle has length at most three. At every
centre except two the slopes include 5 and 4, whose ratio generates all units. -/

public section

namespace Butson.Secant

open Equiv Equiv.Perm
attribute [local instance] sevenPrime

noncomputable section

local notation "σ" => sevenExample
local notation "F" => ZMod 7

/-- Pick the smallest of a point and its first two images. -/
private def first (c x : F) : F :=
  let y := rho σ c x
  let z := rho σ c y
  if x.val ≤ y.val ∧ x.val ≤ z.val then x else if y.val ≤ z.val then y else z

private theorem first_mem (c x : F) : (rho σ c).SameCycle x (first c x) := by
  have h := SameCycle.refl (rho σ c) x
  unfold first
  dsimp only
  split
  · exact h
  split
  · exact h.apply_right
  · exact h.apply_right.apply_right

private theorem first_step : ∀ c x : F, first c (rho σ c x) = first c x := by decide

private theorem first_eq (c : F) {x y : F} (h : (rho σ c).SameCycle x y) :
    first c x = first c y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, first_step, ih]

private def representatives (c : F) : Cycles σ c ≃ {x : F // first c x = x} where
  toFun := Quotient.lift (fun x => ⟨first c x, (first_eq c (first_mem c x)).symm⟩)
    (fun _ _ h => Subtype.ext (first_eq c h))
  invFun x := Quotient.mk _ x.val
  left_inv q := Quotient.inductionOn q fun x => Quotient.sound (first_mem c x).symm
  right_inv x := Subtype.ext x.property

private theorem first_count : ∀ c : F,
    (Finset.univ.filter (fun x => first c x = x)).card = if c = 2 then 3 else 5 := by
  decide

private theorem cycles (c : F) : b σ c = if c = 2 then 3 else 5 := by
  rw [b, Nat.card_congr (representatives c), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact first_count c

private theorem ordinary_slopes : ∀ c : F, c ≠ 2 →
    (∃ y, y ≠ c ∧ σ c - σ y = 5 * (c - y)) ∧
    (∃ y, y ≠ c ∧ σ c - σ y = 4 * (c - y)) := by decide

private theorem generator : ∀ x : F, x ≠ 0 → ∃ k : Fin 6, (3 : F) ^ k.val = x := by decide

private theorem cubes : ∀ y : F, y ≠ 2 → (σ 2 - σ y) ^ 3 = (2 - y) ^ 3 := by decide

private theorem ordinary_index {c : F} (hc : c ≠ 2) : m σ c = 1 := by
  let a : Fˣ := Units.mk0 5 (by decide)
  let b : Fˣ := Units.mk0 4 (by decide)
  let g : Fˣ := Units.mk0 3 (by decide)
  obtain ⟨⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩ := ordinary_slopes c hc
  have ha : a ∈ D σ c := ⟨y, hy, (div_eq_iff (sub_ne_zero.mpr hy.symm)).mpr ey⟩
  have hb : b ∈ D σ c := ⟨z, hz, (div_eq_iff (sub_ne_zero.mpr hz.symm)).mpr ez⟩
  have h : g ∈ ratioGroup σ c := by
    refine Subgroup.subset_closure ⟨a, ha, b, hb, ?_⟩
    rw [eq_div_iff_mul_eq']
    exact Units.ext (by decide : (3 : F) * 4 = 5)
  rw [m, Subgroup.index_eq_one]
  apply top_unique
  intro x _
  obtain ⟨k, hk⟩ := generator x.val x.ne_zero
  have e : g ^ k.val = x := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)
  rw [← e]
  exact (ratioGroup σ c).pow_mem h k.val

private theorem slope_cube {d : Fˣ} (hd : d ∈ D σ 2) : d ^ 3 = 1 := by
  obtain ⟨y, hy, e⟩ := hd
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ← e, div_pow, cubes y hy,
    div_self (pow_ne_zero _ (sub_ne_zero.mpr hy.symm)), Units.val_one]

private theorem special_index : m σ 2 = 2 := by
  have cube {g : Fˣ} (hg : g ∈ ratioGroup σ 2) : g ^ 3 = 1 := by
    unfold ratioGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [div_pow, slope_cube ha, slope_cube hb, div_one]
    | one => rw [one_pow]
    | mul g h _ _ ig ih => rw [mul_pow, ig, ih, one_mul]
    | inv g _ ig => rw [inv_pow, ig, inv_one]
  have not_one : m σ 2 ≠ 1 := by
    rw [m, Ne, Subgroup.index_eq_one]
    intro ht
    let g : Fˣ := Units.mk0 3 (by decide)
    have e := congrArg Units.val (cube (g := g) (by rw [ht]; exact Subgroup.mem_top _))
    rw [Units.val_pow_eq_pow_val, Units.val_one] at e
    exact (by decide : (3 : F) ^ 3 ≠ 1) e
  have lo : 0 < m σ 2 := Subgroup.index_pos
  have hi := index_lt_cycles σ 2
  rw [cycles, ite_eq_left rfl] at hi
  omega

private theorem indices (c : F) : m σ c = if c = 2 then 2 else 1 := by
  split
  · subst c
    exact special_index
  · exact ordinary_index ‹_›

/-- The displayed three-cycle gives gap 108, exceeding the transposition's 90. -/
theorem seven_comparison : SevenComparison := by
  let τ : Perm F := swap 0 1
  have br : (∑ c, b σ c) = 33 := by
    simp only [cycles]
    decide
  have mq : (∑ c, m σ c) = 8 := by
    simp only [indices]
    decide
  have r : realCount σ = 289 := by
    rw [realCount, br]
    decide
  have q : rationalCount σ = 181 := by
    rw [rationalCount, mq]
    decide
  have gs : gap σ = 108 := by rw [gap, r, q]
  have ht := Transposition.totals 7 (by decide)
  have rt : realCount τ = 289 := by
    rw [realCount, ht.1]
    decide
  have qt : rationalCount τ = 199 := by
    rw [rationalCount, ht.2.1]
    decide
  have gt : gap τ = 90 := by rw [gap, rt, qt]
  have lt : gap τ < gap σ := by rw [gt, gs]; decide
  exact ⟨by decide, r, q, gs, rt, qt, gt, lt,
    lt.trans_le (Finset.le_sup (f := gap) (Finset.mem_univ σ))⟩

end

end Butson.Secant
