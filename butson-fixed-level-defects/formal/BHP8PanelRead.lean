module

public import BHP8PeakBlocks

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fintype.Prod

public section

/- A surjective synthesis on nine coordinates determines a split frame.
   The left inverse is read after projection, not assumed to be the
   conjugate transpose of the synthesis. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Panel

open Butson.EightMoment.Rotation (Mat block Projection)

variable {K : Mat Cell}

/-- Nine complex coordinates indexed by an axis basis element and a Cartesian component. -/
abbrev Lane := TripleIndex → ℂ

/-- Matrix of the given coordinate map into the rotation block in the ambient basis. -/
private def encode (F : Lane →ₗ[ℂ] block K) : Matrix Cell TripleIndex ℂ :=
  LinearMap.toMatrix' ((block K).subtype.comp F)

private theorem encode_apply (F : Lane →ₗ[ℂ] block K) (x : Lane) :
    (encode F).mulVec x = (F x).val :=
  LinearMap.toMatrix'_mulVec ((block K).subtype.comp F) x

private theorem has_read (p : Projection K 9) (F : Lane →ₗ[ℂ] block K)
    (hF : Function.Surjective F) :
    ∃ D : Matrix TripleIndex Cell ℂ, encode F * D = K ∧ D * encode F = 1 := by
  have hd : Module.finrank ℂ Lane = Module.finrank ℂ (block K) := by
    rw [p.dimension]
    change Module.finrank ℂ (TripleIndex → ℂ) = 9
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  have hi : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hF
  let col (j : Cell) : block K :=
    ⟨K.mulVec (Pi.single j 1), by
      change K.mulVec (K.mulVec (Pi.single j 1)) = _
      rw [Matrix.mulVec_mulVec, p.idem]⟩
  let pull (j : Cell) : Lane := Classical.choose (hF (col j))
  have get (j : Cell) : F (pull j) = col j := Classical.choose_spec (hF (col j))
  let D : Matrix TripleIndex Cell ℂ := Matrix.of fun i j => pull j i
  have hd' : encode F * D = K := by
    apply Matrix.ext
    intro i j
    change (Matrix.mulVec (encode F) (pull j)) i = _
    rw [encode_apply, get]
    change (K.mulVec (Pi.single j 1)) i = _
    exact congrFun (Matrix.mulVec_single_one K j) i
  refine ⟨D,hd',?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec]
  apply hi
  apply Subtype.ext
  rw [← encode_apply F, ← encode_apply F, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hd', ← Matrix.mulVec_mulVec, encode_apply]
  exact (F (Pi.single j 1)).property

/-- Complete an onto map to a rank-nine block with its inverse on that block. -/
def materialize (p : Projection K 9) (F : Lane →ₗ[ℂ] block K)
    (hF : Function.Surjective F) : SplitFrame K where
  embed := encode F
  read := Classical.choose (has_read p F hF)
  project := (Classical.choose_spec (has_read p F hF)).1
  inverse := (Classical.choose_spec (has_read p F hF)).2

theorem materialize_apply (p : Projection K 9) (F : Lane →ₗ[ℂ] block K)
    (hF : Function.Surjective F) (x : Lane) :
    (materialize p F hF).embed.mulVec x = (F x).val := encode_apply F x

end Butson.EightMoment.PeakBridge.Panel
end
