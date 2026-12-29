module

public import Cyc22EraseFourKernel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

public section

open Cyc22.LengthInterface renaming coeff → raw

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
open scoped BigOperators Classical
open Sound Short

/-- Use the very matrix in rankTen, with columns indexed by the original V. -/
abbrev LineKer (q : ℂ) (A V : Finset G) :=
  ↥(LinearMap.ker (subFourier q A V).mulVecLin)

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

theorem size_identity (q : ℂ) (A V : Finset G) :
    (subFourier q A V).rank + Module.finrank ℂ (LineKer q A V) = V.card := by
  have e := LinearMap.finrank_range_add_finrank_ker (subFourier q A V).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_coe] at e
  exact e

/-- A zero-extended input reads the positive Fourier sum, not the inverse one. -/
theorem restricted_row (q : ℂ) (off : ∀ j, j ∉ V → f j = 0) (i : ↥A) :
    (subFourier q A V).mulVecLin (fun j : ↥V => f j.val) i = atRow q f i.val := by
  rw [Matrix.mulVecLin_apply]
  change (∑ j : ↥V, raw q i.val j.val * f j.val) =
    ∑ j : G, f j * raw q i.val j
  calc
    _ = ∑ j : ↥V, f j.val * raw q i.val j.val :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ j ∈ V, f j * raw q i.val j :=
      Finset.sum_finset_coe (fun j => f j * raw q i.val j) V
    _ = _ := Finset.sum_subset (Finset.subset_univ V) fun j _ hj => by
      rw [off j hj, zero_mul]

/-- Restriction of a supported annihilating vector to the submatrix kernel. -/
@[expose] def clip (q : ℂ) (off : ∀ j, j ∉ V → f j = 0)
    (ann : ∀ i ∈ A, atRow q f i = 0) : LineKer q A V := by
  refine ⟨(fun j => f j.val), ?_⟩
  change (subFourier q A V).mulVecLin (fun j => f j.val) = 0
  funext i
  exact (restricted_row q off i).trans (ann i.val i.property)

theorem clip_active (h : Null q A V f) : clip q h.off h.ann ≠ 0 := by
  intro no
  apply h.active
  funext j
  by_cases hj : j ∈ V
  · exact congrArg (fun x : LineKer q A V => x.val ⟨j,hj⟩) no
  · exact h.off j hj

theorem positive_loss (size : V.card = 11) (h : Null q A V f) :
    (subFourier q A V).rank < 11 := by
  have d : Module.finrank ℂ (LineKer q A V) ≠ 0 := by
    intro z
    exact clip_active h
      ((finrank_zero_iff_forall_zero (K := ℂ) (V := LineKer q A V)).mp z _)
  calc
    _ < (subFourier q A V).rank + Module.finrank ℂ (LineKer q A V) :=
      Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero d)
    _ = 11 := (size_identity q A V).trans size

theorem dimension (size : V.card = 11) (ten : (subFourier q A V).rank = 10) :
    Module.finrank ℂ (LineKer q A V) = 1 := by
  have e := size_identity q A V
  rw [ten,size] at e
  exact Nat.add_left_cancel (show 10 + Module.finrank ℂ (LineKer q A V) = 10 + 1 from e)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
end
