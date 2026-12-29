module

public import RFSVZmtImageAtMark
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]

/-- Zariski main applied inside the actual marked stalk. Its finite model
inherits torsion-freeness through two subalgebra inclusions. -/
theorem free_subalgebra_at_mark (p : Ideal A) [p.IsPrime] [Algebra.QuasiFiniteAt R p]
    [Module.IsTorsionFree R (Localization.AtPrime p)] :
    ∃ B : Subalgebra R (markMap R p).range,
      Module.Finite R B ∧ Module.IsTorsionFree R B ∧ Module.Free R B ∧
      (∃ n : ℕ, Nonempty (Module.Basis (Fin n) R B)) ∧
      ∃ r : B, r.val ∉ imageMark R p ∧
        Function.Bijective (Localization.awayMap B.val.toRingHom r) := by
  let : Algebra.FiniteType R (markMap R p).range :=
    Algebra.FiniteType.of_surjective (markMap R p).rangeRestrict
      (markMap R p).rangeRestrict_surjective
  let : Algebra.QuasiFiniteAt R (imageMark R p) := image_quasiFiniteAt R p
  have hm := Algebra.ZariskisMainProperty.of_finiteType (R := R) (imageMark R p)
  obtain ⟨B, hfg, r, hr, hj⟩ :=
    Algebra.ZariskisMainProperty.exists_fg_and_exists_notMem_and_awayMap_bijective
      (imageMark R p) hm
  let : Module.Finite R B := Module.Finite.of_fg hfg
  let : Module.IsTorsionFree R (markMap R p).range := inferInstance
  let : Module.IsTorsionFree R B := inferInstance
  let b := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := B)
  exact ⟨B, inferInstance, inferInstance, Module.Free.of_basis b.2,
    ⟨b.1, ⟨b.2⟩⟩, r, hr, hj⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
