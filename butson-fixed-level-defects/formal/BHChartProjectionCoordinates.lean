module

public import BHChartProjectionStatement

import BHChartProjectionVectors

import BHP7LiteralReadout
import Mathlib.LinearAlgebra.Dimension.Free

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst)
open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)
open Butson.EightGap

theorem mem_tangent (X : Matrix (Fin 6) (Fin 6) ℝ) :
    X ∈ tangent ↔ X ∈ atFirst Complex.ofRealHom base 0 := by
  let V := rows Complex.ofRealHom base ⊓ anchored ℝ 0
  have e : atFirst Complex.ofRealHom base 0 = (V : Set _) := rfl
  rw [tangent, e, Submodule.span_eq]
  rfl

/- In the quadratic gap theorem take the real Hadamard matrix [1].
   The original equation space embeds by adding an index in Fin 1. -/
private theorem dimension : Module.finrank ℝ tangent ≤ 4 := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  have hk : RealHadamard K := by
    refine ⟨fun _ _ => Or.inl rfl, ?_⟩
    intro i j
    simp [K, Subsingleton.elim i j]
  let V := rows Complex.ofRealHom (ordered K base) ⊓ anchored ℝ (0, 0)
  have rank : Module.finrank ℝ V = 4 := by
    have d := ((Spin.Digits.Six.literal_readout.1 K hk).2.2 (0, 0)).1
    rw [Fintype.card_fin] at d
    exact d
  let copy (X : ↥tangent) : Matrix (Fin 1 × Fin 6) (Fin 1 × Fin 6) ℝ :=
    Matrix.of fun i j => X.val i.2 j.2
  have member (X : ↥tangent) : copy X ∈ V := by
    have hx := (mem_tangent _).mp X.property
    refine ⟨?_, fun i => hx.2.1 i.2, fun j => hx.2.2 j.2⟩
    intro i k ne
    have distinct : i.2 ≠ k.2 := fun h => ne (Prod.ext (Subsingleton.elim _ _) h)
    rw [Fintype.sum_prod_type]
    simpa [copy, ordered, liftK, K] using hx.1 i.2 k.2 distinct
  let f : ↥tangent →ₗ[ℝ] ↥V :=
    { toFun := fun X => ⟨copy X, member X⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro X Y h
    exact Subtype.ext (Matrix.ext fun i j =>
      congrArg (fun M : ↥V => M.val (0,i) (0,j)) h)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq rank

/-- Read the four printed entries in order. -/
@[expose] def coordinates : ↥tangent →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X j := X.val (selected j).1 (selected j).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem onto : Function.Surjective coordinates := by
  intro v
  let X := ∑ g : Fin 4, (v g / 4) • vector g
  have hx : X ∈ tangent := by
    apply tangent.sum_mem
    intro g _
    exact tangent.smul_mem _ ((mem_tangent _).mpr (vector_tangent g))
  refine ⟨⟨X,hx⟩, ?_⟩
  funext j
  change X (selected j).1 (selected j).2 = v j
  simp [X, Matrix.sum_apply, vector_selected]

theorem coordinates_bijective : Function.Bijective coordinates := by
  apply OrzechProperty.bijective_of_surjective_of_finrank_le coordinates onto
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact dimension

theorem third_row :
    ∃ X, X ∈ atFirst Complex.ofRealHom base 0 ∧ X 2 = ![0,0,-1,0,Real.sqrt 2,-1] := by
  have mem := (mem_tangent _).mpr (vector_tangent 1)
  refine ⟨(-1 / 2 : ℝ) • vector 1, (mem_tangent _).mp (tangent.smul_mem _ mem), ?_⟩
  funext j
  fin_cases j <;> norm_num [vector, data]
  ring

end BHChartProjection
end
