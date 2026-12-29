module

public import RFSVFiniteSpecialize
public import Mathlib.LinearAlgebra.Basis.Defs

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

/-- Length-n column of complex coordinates. -/
abbrev Col (n : ℕ) := Fin n → ℂ

/-- Polynomial basis coordinates evaluated at the parameter. -/
noncomputable abbrev fibreCoords (ε : ℂ) (x : B) : Col n :=
  fun i => (β.equivFun x i).eval ε

/-- Element represented by a constant column in the free basis. -/
noncomputable abbrev constantRep (c : Col n) : B :=
  β.equivFun.symm (fun i => C (c i))

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
theorem specialize_constant (ε : ℂ) (c : Col n) :
    fibreCoords β ε (constantRep β c) = c := by
  funext i
  rw [fibreCoords, constantRep, LinearEquiv.apply_symm_apply, eval_C]

/-- Linear map sending a complex column to its combination of the specialized basis vectors. -/
@[expose] noncomputable def assemble (ε : ℂ) : Col n →ₗ[ℂ] AtLevel ε B where
  toFun c := ∑ i, c i • reduceAt ε B (β i)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_assoc]

omit [IsScalarTower ℂ ℂ[X] B] in
theorem assemble_apply (ε : ℂ) (c : Col n) :
    assemble β ε c = ∑ i, c i • reduceAt ε B (β i) := rfl

theorem assemble_specialize (ε : ℂ) (x : B) :
    assemble β ε (fibreCoords β ε x) = reduceAt ε B x := by
  have h := congrArg (reduceAt ε B) (β.sum_equivFun x)
  simp only [_root_.map_sum, reduce_smul] at h
  exact h

theorem assemble_constant (ε : ℂ) (c : Col n) :
    assemble β ε c = reduceAt ε B (constantRep β c) := by
  have h := assemble_specialize β ε (constantRep β c)
  rwa [specialize_constant] at h

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
