module

public import RFLocalPolynomials
public import RFLocalEvaluation
import Mathlib.Algebra.Algebra.Equiv

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

attribute [local instance] prime_at_char

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T)

/-- Polynomial ring localized at the distinguished chart point. -/
noncomputable abbrev here :=
  PointLoc (marked (ι := ι) P)

/-- Local factor of the chart equations at that point. -/
noncomputable abbrev stalk :=
  PointFactor (poly P b D.w) (marked P)

/-- Quotient map from the local polynomial ring to the chart factor. -/
noncomputable abbrev qmap : here (ι := ι) P →ₐ[ℂ] stalk P b :=
  Ideal.Quotient.mkₐ ℂ (rowsIn (here (ι := ι) P) (poly P b D.w))

/-- Map of chart polynomials into the local factor. -/
noncomputable abbrev qpoly : MvPolynomial (Index I ι) ℂ →ₐ[ℂ] stalk P b :=
  (qmap P b).comp
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Index I ι) ℂ) (here (ι := ι) P))

theorem stalk_polynomial (hk : D.normal P.u P.v ≠ 0)
    (f : MvPolynomial (Index I ι) ℂ) :
    qpoly P b f = algebraMap ℂ (stalk P b) (MvPolynomial.eval (marked P) f) := by
  refine polynomial_readback P b hk (qpoly P b) ?_ f
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

theorem stalk_surjective (hk : D.normal P.u P.v ≠ 0) :
    Function.Surjective (Algebra.ofId ℂ (stalk P b)) := by
  let p := marked (ι := ι) P
  let φ := algebraMap ℂ (stalk P b)
  intro a
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective ℂ (rowsIn (here (ι := ι) P) (poly P b D.w)) a
  obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (markIdeal p).primeCompl y
  have h := congrArg (qmap P b) hd
  rw [map_mul] at h
  change qmap P b y * qpoly P b d.val = qpoly P b r at h
  change qmap P b y = a at hy
  rw [hy, stalk_polynomial P b hk, stalk_polynomial P b hk] at h
  have hu : MvPolynomial.eval p d.val ≠ 0 := (point_units p d).ne_zero
  refine ⟨MvPolynomial.eval p r / MvPolynomial.eval p d.val, ?_⟩
  change φ (MvPolynomial.eval p r / MvPolynomial.eval p d.val) = a
  rw [div_eq_mul_inv, map_mul]
  change a * φ (MvPolynomial.eval p d.val) = φ (MvPolynomial.eval p r) at h
  rw [← h, mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, mul_one]

/-- Local factor identified with the complex numbers under the nonzero normal condition. -/
noncomputable def stalkEquiv (hk : D.normal P.u P.v ≠ 0) : stalk P b ≃ₐ[ℂ] ℂ := by
  letI : Nontrivial (stalk P b) :=
    point_nontrivial _ _ (poly_zero P b hk)
  exact (AlgEquiv.ofBijective (Algebra.ofId ℂ (stalk P b))
    ⟨(Algebra.ofId ℂ (stalk P b)).injective, stalk_surjective P b hk⟩).symm

theorem stalk_length (hk : D.normal P.u P.v ≠ 0) :
    FreeBasis.pointLength (poly P b D.w) (marked P) = 1 :=
  (stalkEquiv P b hk).toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℂ)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
