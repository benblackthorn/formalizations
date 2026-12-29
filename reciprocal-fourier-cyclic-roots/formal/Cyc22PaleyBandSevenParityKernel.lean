module

public import Cyc22PaleyBandSevenParityDeterminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

open Legendre.Kary.Signed.C22PrimeNewton (atValue)

variable {U V : Shore}
variable {K : Type*} [Field K] [CharP K 2]

theorem residue_kernel (w : Wave K) (l : F) (e : ↥V ≃ ↥U)
    (hv : doubles V = 0) (x : ↥V → K) (j : ↥V) (hx : x j ≠ 0)
    (he : ((atValue (w.cell l)).mapMatrix (squarePoly e)).mulVec x = 0) :
    Failure w (U.image c22ActualSiteResidue) (V.image c22ActualSiteResidue) l := by
  let r := fun t : ↥V => c22ActualSiteResidue t.val
  have hi : Function.Injective r :=
    fun a b h => Subtype.ext ((no_repeat hv).2 a.property b.property h)
  let f := Function.extend r x (fun _ => 0)
  have hf (i : ↥V) : f (c22ActualSiteResidue i.val) = x i := hi.extend_apply x _ i
  refine ⟨f,⟨_,Finset.mem_image_of_mem _ j.property,?_⟩,?_⟩
  · rw [hf]
    exact hx
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
  let g := fun t : Fin 22 => f (c22ActualSiteResidue t) *
    w.cell (l*c22ActualSiteResidue i*c22ActualSiteResidue t)
  rw [Finset.sum_image (no_repeat hv).2]
  change (∑ t ∈ V, g t) = 0
  rw [Finset.sum_subtype V (fun _ => Iff.rfl) g]
  have h := congrFun he k
  change (∑ t : ↥V, atValue (w.cell l) (cellPoly (e k).val t.val) * x t) = 0 at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro t _
  unfold g
  rw [hf,at_binary,hk,mul_comm]

theorem binary_failure (w : Wave K) (l : F) (e : ↥V ≃ ↥U)
    (hv : doubles V = 0)
    (hz : ((atValue (w.cell l)).mapMatrix (squarePoly e)).det = 0) :
    Failure w (U.image c22ActualSiteResidue) (V.image c22ActualSiteResidue) l := by
  let M := (atValue (w.cell l)).mapMatrix (squarePoly e)
  by_contra hn
  have hi : Function.Injective M.mulVec := by
    intro a b h
    funext j
    by_contra hj
    apply hn
    refine residue_kernel w l e hv (a-b) j (sub_ne_zero.mpr hj) ?_
    change M.mulVec (a-b) = 0
    rw [Matrix.mulVec_sub,h,sub_self]
  have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hi
  exact ((M.isUnit_iff_isUnit_det.mp hu).ne_zero) hz

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
