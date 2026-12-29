module

import Mathlib.LinearAlgebra.Dimension.Finite
public import BHT11AmplifyStatement
public import BHMainTangentCore
import BHT11PrimeMarkDimension

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify BHT11Prime.MarkCut
open scoped ComplexConjugate BigOperators

variable {I K : Type} [Fintype I] [Field K]

theorem full_space (σ : K →+* ℂ) (H : Matrix I I ℂ) :
    full σ H = Module.finrank K ↥(space σ H) := by
  have e : Submodule.span K (↑(space σ H) : Set (Matrix I I K)) = space σ H := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun _ hx => hx)
    · exact fun _ hx => Submodule.subset_span hx
  exact congrArg (fun L : Submodule K (Matrix I I K) => Module.finrank K ↥L) e

theorem cut_full (σ : K →+* ℂ) (H : Matrix I I ℂ) (h : hadamard H) (a b : I) :
    full σ H = (2 * Fintype.card I - 1) + held σ H a b := by
  classical
  exact (full_space σ H).trans (cut (space σ H) σ H (fun _ => Iff.rfl) h.2.2 a b)

theorem one_at (L : Submodule K (Matrix I I K)) (X : Matrix I I K)
    (hx : X ∈ L) (i j : I) (entry : X i j = 1) :
    0 < Module.finrank K ↥L := by
  classical
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨X,hx⟩, ?_⟩
  intro he
  have e := congrArg (fun Y : ↥L => Y.val i j) he
  change X i j = 0 at e
  exact one_ne_zero (entry.symm.trans e)

theorem full_pos [Nonempty I] (σ : K →+* ℂ) (H : Matrix I I ℂ) :
    0 < full σ H := by
  rw [full_space]
  let X : Matrix I I K := Matrix.of fun _ _ => 1
  have hx : X ∈ space σ H := by
    change Ordered σ H X
    intro i t _
    simp [X]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact one_at _ X hx i i rfl

end BHMain.Exceptional
