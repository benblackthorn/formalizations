module

public import RFSVZmtClearKernel
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.SurjectiveOnStalks

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- Algebra map from the original ring to its localization at the marked prime. -/
noncomputable abbrev markMap (p : Ideal A) [p.IsPrime] :
    A →ₐ[R] Localization.AtPrime p :=
  IsScalarTower.toAlgHom R A (Localization.AtPrime p)

/-- Maximal ideal of the localization pulled back to the image of the marked map. -/
noncomputable abbrev imageMark (p : Ideal A) [p.IsPrime] : Ideal (markMap R p).range :=
  (IsLocalRing.maximalIdeal (Localization.AtPrime p)).comap (markMap R p).range.val.toRingHom

theorem imageMark_membership (p : Ideal A) [p.IsPrime] (x : A) :
    (markMap R p).rangeRestrict x ∈ imageMark R p ↔ x ∈ p :=
  IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p x

theorem image_principal_open [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] :
    ∃ a : A, a ∉ p ∧
      Function.Bijective (Localization.awayMap (markMap R p).rangeRestrict.toRingHom a) := by
  refine kernel_open_atPrime p (markMap R p).rangeRestrict.toRingHom
    (markMap R p).rangeRestrict_surjective ?_
  intro x hx
  exact congrArg (fun y : (markMap R p).range => y.val) hx

theorem image_quasiFiniteAt (p : Ideal A) [p.IsPrime] [Algebra.QuasiFiniteAt R p] :
    Algebra.QuasiFiniteAt R (imageMark R p) := by
  let f := (markMap R p).rangeRestrict
  have hs : Function.Surjective f.toRingHom := (markMap R p).rangeRestrict_surjective
  apply Algebra.QuasiFiniteAt.of_surjectiveOnStalks p f
    (RingHom.surjectiveOnStalks_of_surjective hs)
  apply Ideal.ext
  intro x
  exact (imageMark_membership R p x).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
