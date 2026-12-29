module

public import RFSVSpecialAffine
public import RFSVSpecialLocal
public import Mathlib.RingTheory.Spectrum.Prime.Defs

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k ι : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- Prime corresponding to the kernel of an algebra character. -/
noncomputable abbrev charPoint (χ : A →ₐ[k] k) : PrimeSpectrum A :=
  ⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime χ.toRingHom⟩

/-- Localization at the prime of the given character. -/
abbrev AtCharacter (χ : A →ₐ[k] k) :=
  @Localization.AtPrime A _ (charPoint χ).asIdeal (charPoint χ).isPrime

/-- Canonical map from the algebra to its localization at the character. -/
noncomputable abbrev germ (χ : A →ₐ[k] k) := algebraMap A (AtCharacter χ)

variable (F H : ι → MvPolynomial ι k) (ε : k) (q : ι → k)
  (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)

include hq in
theorem fixed_vanish : fixedIdeal F H ε ≤ RingHom.ker (MvPolynomial.eval q) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact RingHom.mem_ker.mpr (hq i)

/-- Evaluation at a solution of the fixed parameter equations. -/
@[expose] noncomputable def fixedEval : Fixed F H ε →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval q) fun _ h =>
    RingHom.mem_ker.mp (fixed_vanish F H ε q hq h)

theorem fixedEval_mk (g : MvPolynomial ι k) :
    fixedEval F H ε q hq (fixedClass F H ε g) = MvPolynomial.eval q g :=
  rfl

/-- Evaluation character transported to the corresponding level of the total family. -/
noncomputable abbrev levelEval : AtLevel ε (Total F H) →ₐ[k] k :=
  (fixedEval F H ε q hq).comp (affine F H ε).toAlgHom

theorem levelEval_mk (r : MvPolynomial ι k[X]) :
    levelEval F H ε q hq (levelClass F H ε r) = atParameter q ε r := by
  change fixedEval F H ε q hq (affine F H ε (levelClass F H ε r)) = _
  rw [affine_mk, fixedEval_mk, eval_down]

theorem eval_prepoint :
    prepoint (fixedIdeal F H ε) (charPoint (fixedEval F H ε q hq)).asIdeal =
      RingHom.ker (MvPolynomial.eval q) := by
  apply Ideal.ext
  intro g
  change fixedEval F H ε q hq (fixedClass F H ε g) = 0 ↔ MvPolynomial.eval q g = 0
  rw [fixedEval_mk]

theorem eval_comap :
    (charPoint (fixedEval F H ε q hq)).asIdeal =
      (charPoint (levelEval F H ε q hq)).asIdeal.comap (affine F H ε).symm := by
  apply Ideal.ext
  intro g
  change fixedEval F H ε q hq g = 0 ↔
    fixedEval F H ε q hq (affine F H ε ((affine F H ε).symm g)) = 0
  rw [AlgEquiv.apply_symm_apply]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
