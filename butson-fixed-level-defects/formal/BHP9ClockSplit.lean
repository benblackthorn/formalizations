module

public import BHP9ClockMove

import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- A common clock eigenbasis works for a noncommuting family of seed
   letters. Each mode carries a simultaneous inverse-eigenvalue space. -/
noncomputable section
namespace BHP9.Clock.ProductFrame
open Butson.SheetMeasure.Moments (tensor)

variable {I C J U : Type} [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- Restrict the coordinate change to identify the separate sectors with the fixed space. -/
private def pieces (r : ℕ) (A : U → Matrix J J ℂ)
    (B : U → Matrix I I ℂ) (χ : (Fin r → C) → U → ℂ)
    (F : Columns I C r ≃ₗ[ℂ] Signals J r)
    (hf : ∀ v : Columns I C r, F v ∈ sector A 1 r ↔ ∀ z, v z ∈ sector B (χ z) r) :
    (∀ z : Fin r → C, ↥(sector B (χ z) r)) ≃ₗ[ℂ] ↥(sector A 1 r) where
  toFun v := ⟨F (fun z => (v z).val), (hf _).mpr fun z => (v z).property⟩
  invFun w z := ⟨F.symm w.val z, (hf (F.symm w.val)).mp
    (by rw [F.apply_symm_apply]; exact w.property) z⟩
  left_inv v := by
    funext z
    apply Subtype.ext
    exact congrFun (F.symm_apply_apply (fun t => (v t).val)) z
  right_inv w := by
    apply Subtype.ext
    exact F.apply_symm_apply w.val
  map_add' v w := by
    apply Subtype.ext
    exact map_add F (fun z => (v z).val) (fun z => (w z).val)
  map_smul' c v := by
    apply Subtype.ext
    exact map_smul F c (fun z => (v z).val)

theorem split_rank (r : ℕ) (e : J ≃ I × C)
    (A : U → Matrix J J ℂ) (B : U → Matrix I I ℂ)
    (D : U → Matrix C C ℂ) (E L : Matrix C C ℂ)
    (d : U → C → ℂ) (χ : (Fin r → C) → U → ℂ)
    (left : L * E = 1) (right : E * L = 1)
    (h : ∀ u x y, A u x y = B u (e x).1 (e y).1 * D u (e x).2 (e y).2)
    (hd : ∀ u c z, (D u * E) c z = E c z * d u z)
    (hi : ∀ z u, phase (d u) z * χ z u = 1) :
    mult A 1 r = ∑ z : Fin r → C, mult B (χ z) r := by
  let F := changeBasis e E L left right r
  have hf (v : Columns I C r) :
      F v ∈ sector A 1 r ↔ ∀ z, v z ∈ sector B (χ z) r := by
    have step (u : U) :
        (tensor r (A u)).mulVec (F v) =
          F (fun z => phase (d u) z • (tensor r (B u)).mulVec (v z)) :=
      move e (A u) (B u) (D u) E (d u) (h u) (hd u) v
    constructor
    · intro hv z u
      have fixed : (tensor r (A u)).mulVec (F v) = (1 : U → ℂ) u • F v := hv u
      rw [Pi.one_apply, one_smul, step] at fixed
      have hz : phase (d u) z • (tensor r (B u)).mulVec (v z) = v z :=
        congrFun (F.injective fixed) z
      change (tensor r (B u)).mulVec (v z) = χ z u • v z
      calc
        _ = (χ z u * phase (d u) z) • (tensor r (B u)).mulVec (v z) := by
          rw [mul_comm, hi z u, one_smul]
        _ = _ := by rw [mul_smul, hz]
    · intro hv u
      change (tensor r (A u)).mulVec (F v) = (1 : U → ℂ) u • F v
      rw [Pi.one_apply, one_smul, step]
      apply congrArg F
      funext z
      have hz : (tensor r (B u)).mulVec (v z) = χ z u • v z := hv z u
      rw [hz, ← mul_smul, hi z u, one_smul]
  have eq := (pieces r A B χ F hf).finrank_eq
  rw [Module.finrank_pi_fintype] at eq
  exact eq.symm

end BHP9.Clock.ProductFrame
end
