module

public import Cyc22DigitsLabelCentralFlatColumns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- Complex signal on the twenty-two sites. -/
abbrev Word := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22ProjectivePoint

/-- Nonzero word supported on selected rows with transform vanishing on selected columns. -/
structure WordOn (q : C22ProjectiveRoot) (U V : Shore) (w : Word) : Prop where
  active : w ≠ 0
  row : ∀ i, w i ≠ 0 → i ∈ U
  column : ∀ j ∈ V, c22ActualPositiveTransform q w j = 0

/-- Kernel of the transposed ordered Fourier minor. -/
abbrev lineKernel (q : C22ProjectiveRoot) (U V : Shore) :=
  LinearMap.ker (c22OrderedFourierMinor q U V).transpose.mulVecLin

/-- The selected-coordinate mask is Vᶜ, so the row word
annihilates V. The matrix is transposed, not conjugated. -/
theorem loss_kernel (q : C22ProjectiveRoot) (U V : Shore) :
    loss q (sites (U,V)) = (Module.finrank ℂ (lineKernel q U V) : ℤ) := by
  have h := (c22OrderedFourierMinor q U V).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at h
  change (c22OrderedFourierMinor q U V).transpose.rank +
    Module.finrank ℂ (lineKernel q U V) = Module.finrank ℂ (↥U → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_pi,Fintype.card_coe] at h
  rw [loss_sites]
  change (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = _
  omega

variable {q : C22ProjectiveRoot} {U V : Shore} {v w : Word}

/-- Restriction of a word to the indexed subset. -/
abbrev restrictWord (U : Shore) (w : Word) (i : ↥U) := w i.val

theorem restrict_transform (hw : ∀ i, w i ≠ 0 → i ∈ U) (j : ↥V) :
    c22ActualPositiveTransform q w j.val =
      (c22OrderedFourierMinor q U V).transpose.mulVecLin (restrictWord U w) j := by
  let g (i : Fin 22) := w i * q.val ^ (i.val * j.val.val)
  calc
    _ = ∑ i ∈ U, g i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro i _ hi
      have hn : w i = 0 := not_ne_iff.mp fun he => hi (hw i he)
      simp only [g,hn,zero_mul]
    _ = ∑ i : ↥U, g i.val := Finset.sum_subtype U (fun _ => Iff.rfl) g
    _ = _ := by
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change w i.val * q.val ^ (i.val.val * j.val.val) =
        c22OrderedFourierMinor q U V i j * w i.val
      rw [c22OrderedFourierMinor_entry,mul_comm]

theorem WordOn.kernel (h : WordOn q U V w) : restrictWord U w ∈ lineKernel q U V := by
  apply LinearMap.mem_ker.mpr
  funext j
  exact (restrict_transform (q := q) h.row j).symm.trans (h.column j.val j.property)

theorem WordOn.restrict_ne (h : WordOn q U V w) : restrictWord U w ≠ 0 := by
  intro he
  apply h.active
  funext i
  change w i = 0
  by_contra hn
  exact hn (congrFun he ⟨i,h.row i hn⟩)

theorem WordOn.positive (h : WordOn q U V w) : 0 < loss q (sites (U,V)) := by
  have ht : 0 < Module.finrank ℂ (lineKernel q U V) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_,h.kernel⟩,
      fun hz => h.restrict_ne (congrArg Subtype.val hz)⟩
  rw [loss_kernel]
  omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
