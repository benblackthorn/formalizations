module

public import RFSVSpecialPoint
public import RFSVSpecialPairGerm

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k ι : Type*} [Field k] (F H : ι → MvPolynomial ι k) (ε : k)

theorem identify_level (α : AtLevel ε (Total F H) →ₐ[k] k) :
    ∃ (q : ι → k) (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0),
      α = levelEval F H ε q hq := by
  let f := α.comp (affine F H ε).symm.toAlgHom
  let g := f.comp (Ideal.Quotient.mkₐ k (fixedIdeal F H ε))
  let q : ι → k := fun i => g (MvPolynomial.X i)
  have hv (r : MvPolynomial ι k) : f (fixedClass F H ε r) = MvPolynomial.eval q r :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique g) r
  have hq (i : ι) : MvPolynomial.eval q (fixedRows F H ε i) = 0 := by
    rw [← hv, fixed_row_zero, map_zero]
  have he : f = fixedEval F H ε q hq := by
    apply AlgHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hv r).trans (fixedEval_mk F H ε q hq r).symm
  refine ⟨q, hq, ?_⟩
  apply AlgHom.ext
  intro x
  change α x = fixedEval F H ε q hq (affine F H ε x)
  rw [← he]
  change α x = α ((affine F H ε).symm (affine F H ε x))
  rw [AlgEquiv.symm_apply_apply]

theorem levelEval_X (q : ι → k) (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)
    (i : ι) : levelEval F H ε q hq (levelClass F H ε (MvPolynomial.X i)) = q i := by
  rw [levelEval_mk, atParameter, MvPolynomial.eval₂Hom_X']

theorem level_injective (p q : ι → k)
    (hp : ∀ i, MvPolynomial.eval p (fixedRows F H ε i) = 0)
    (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)
    (he : levelEval F H ε p hp = levelEval F H ε q hq) : p = q := by
  funext i
  rw [← levelEval_X F H ε p hp i, he, levelEval_X]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
