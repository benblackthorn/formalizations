module

public import Cyc22ElevenMatrix
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- At stage k all equations with index t ≥ k survive on the same
   physical null vector. Nonzero differences are cancelled only over ℂ. -/
noncomputable section
namespace Cyc22.Prime11
open scoped BigOperators Classical

open Polynomial
variable {T : Type} [Fintype T]

/-- Weighted sum of evaluated divided powers at a fixed node and order. -/
@[expose] def value (ω : ℂ) (p : ℕ → ℤ[X]) (j : T → ℕ) (v : T → ℂ) (k t : ℕ) : ℂ :=
  ∑ x : T, liftAt ω (divPower p (j x) k (p t)) * v x

theorem zero_stage (ω : ℂ) (p : ℕ → ℤ[X]) (j : T → ℕ) (v : T → ℂ) (t : ℕ) :
    value ω p j v 0 t = ∑ x : T, (liftAt ω (p t))^(j x) * v x := by
  simp only [value,initial,map_pow]

theorem row_difference (ω : ℂ) (p : ℕ → ℤ[X]) (j : T → ℕ)
    (v : T → ℂ) (k t : ℕ) :
    value ω p j v k t - value ω p j v k k =
      (liftAt ω (p t) - liftAt ω (p k)) * value ω p j v (k+1) t := by
  unfold value
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← sub_mul,← map_sub,difference,map_mul,map_sub,mul_assoc]

theorem propagate (ω : ℂ) (p : ℕ → ℤ[X]) (j : T → ℕ) (v : T → ℂ)
    (hd : ∀ k t, k < t → t < Fintype.card T → liftAt ω (p t) ≠ liftAt ω (p k))
    (h : ∀ t < Fintype.card T, value ω p j v 0 t = 0)
    (k t : ℕ) (hk : k ≤ t) (ht : t < Fintype.card T) :
    value ω p j v k t = 0 := by
  induction k generalizing t with
  | zero => exact h t ht
  | succ k ih =>
    have he := row_difference ω p j v k t
    rw [ih t (Nat.le_trans (Nat.le_succ _) hk) ht,ih k le_rfl (Nat.lt_trans hk ht),sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr (hd k t hk ht))

theorem coefficients_zero [DecidableEq T] {ω : ℂ} (hw : IsPrimitiveRoot ω 11)
    (p : ℕ → ℤ[X]) (hp : ∀ i, residue (p i) = 1)
    (hd : ∀ k t, k < t → t < Fintype.card T → liftAt ω (p t) ≠ liftAt ω (p k))
    (j : T → ℕ) (hj : Function.Injective (fun i => (j i : F))) (v : T → ℂ)
    (h : ∀ t < Fintype.card T, value ω p j v 0 t = 0) : v = 0 := by
  let d : T ≃ Fin (Fintype.card T) := Fintype.equivFinOfCardEq rfl
  apply jet_inj hw p hp j hj d
  funext i
  change value ω p j v (d i).val (d i).val = value ω p j 0 (d i).val (d i).val
  rw [propagate ω p j v hd h _ _ le_rfl (d i).isLt]
  simp only [value,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

end Cyc22.Prime11
end
