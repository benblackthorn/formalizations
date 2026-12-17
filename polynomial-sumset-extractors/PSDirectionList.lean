module

public import PSDirectionData
import PSEvalProofs
import PSRare
import Mathlib.Algebra.Field.ZMod

/-! Simultaneous prescription of derivatives along directions independent modulo a subspace. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n t d h : ℕ}

private theorem direction_forms (U : Submodule F (V n)) (a : Fin h → V n)
    (ha : LinearIndependent F (U.mkQ ∘ a)) :
    ∃ K : V n →ₗ[F] V h, (∀ x : U, K x.val = 0) ∧
      ∀ i j, K (a i) j = if i = j then 1 else 0 := by
  let B := Module.Basis.span ha
  obtain ⟨L, hL⟩ := B.equivFun.toLinearMap.exists_extend
  refine ⟨L.comp U.mkQ, ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero U).mpr x.property, map_zero]
  · intro i j
    have he := LinearMap.congr_fun hL (B i)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coe_span_apply] at he
    exact (congrFun he j).trans (B.equivFun_self i j)

/-- Prescribe all restricted derivatives at once. The translation in each factor
cancels its own shift, and the dual forms cancel the other terms. -/
private theorem prescribe_derivatives (U : Submodule F (V n)) (X : V t ≃ₗ[F] U)
    (a : Fin h → V n) (ha : LinearIndependent F (U.mkQ ∘ a)) (w : Fin h → Coeff t d) :
    ∃ q : Coeff n (d + 1), ∀ i y,
      eval q ((X y).val + a i) + eval q (X y).val = eval (w i) y := by
  obtain ⟨K, hzero, hdual⟩ := direction_forms U a ha
  obtain ⟨π, hπ⟩ := X.symm.toLinearMap.exists_extend
  have hcoord (y : V t) : π (X y).val = y :=
    (LinearMap.congr_fun hπ (X y)).trans (X.symm_apply_apply y)
  choose q hq using fun i => lift_factor ((LinearMap.proj i).comp K) π (a i) (w i)
  have hsum (x : V n) :
      eval (∑ j, q j) x = ∑ j, K x j * eval (w j) (π (x - a j)) := by
    simpa only [one_smul, one_mul, hq, LinearMap.comp_apply, LinearMap.proj_apply] using
      eval_sum_smul Finset.univ (fun _ => 1) q x
  refine ⟨∑ j, q j, fun i y => ?_⟩
  rw [hsum, hsum, map_add, hzero, zero_add]
  simp only [hdual, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, add_sub_cancel_right, hcoord, Finset.sum_const_zero, add_zero]

private theorem rare_shifted_list {α : Type} [Fintype α] [AddGroup α] {P : α → Prop}
    {r : ℕ} (hp : Rare P r) (g : Fin h → α) :
    Rare (fun w : Fin h → α => ∀ i, P (g i + w i)) (h * r) := by
  let e : {w : Fin h → α // ∀ i, P (g i + w i)} ≃ (Fin h → {x // P x}) :=
    (Equiv.subtypeEquiv (Equiv.addLeft g) (fun _ => Iff.rfl)).trans
      (Equiv.subtypePiEquivPi (p := fun _ => P))
  unfold Rare
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Fintype.card_fun, Fintype.card_fin,
    Nat.mul_comm h r, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left hp h

/-- For a fixed list independent modulo the subspace, the exponents in the
single-derivative bound add across the list. -/
theorem direction_list_tail : DirectionRestriction → DirectionListTail := by
  intro restriction n t d h b r hd hrare U a ht ha
  let X : V t ≃ₗ[F] U := LinearEquiv.ofFinrankEq _ _ (by simp [V, ht])
  choose g hg hbad using fun f i => restriction n t d hd f U X (a i)
  choose lift hlift using prescribe_derivatives (d := d) U X a ha
  apply rare_translate lift
  intro f
  apply rare_of_imp (rare_shifted_list hrare (g f)) (le := le_rfl)
  intro w hw i
  have add_eval {m D : ℕ} (p q : Coeff m D) (x : V m) :
      eval (p + q) x = eval p x + eval q x := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have shift : g (f + lift w) i = g f i + w i := by
    apply eval_injective
    funext y
    rw [hg, add_eval, add_eval, add_add_add_comm, hlift, add_eval, hg]
  rw [← shift]
  exact hbad _ i b (hw i)

end PolynomialSums
