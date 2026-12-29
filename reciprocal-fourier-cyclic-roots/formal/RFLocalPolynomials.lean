module

public import RFLocalUniqueness
public import Mathlib.Algebra.MvPolynomial.Eval

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Polynomial chart rows at the given weights. -/
noncomputable abbrev poly (w : I → ℂ) :
    Index I ι → MvPolynomial (Index I ι) ℂ := rows P b w MvPolynomial.X

theorem eval_poly (w : I → ℂ) (z : Index I ι → ℂ) (j : Index I ι) :
    MvPolynomial.eval z (poly P b w j) = rows P b w z j := by
  have h := map_rows P b (MvPolynomial.aeval (R := ℂ) z) w MvPolynomial.X j
  have he : (MvPolynomial.aeval (R := ℂ) z) ∘ MvPolynomial.X = z :=
    funext (MvPolynomial.aeval_X z)
  rw [he] at h
  exact h

theorem poly_zero (hk : D.normal P.u P.v ≠ 0) :
    ∀ j, MvPolynomial.eval (marked P) (poly P b D.w j) = 0 := by
  intro j
  rw [eval_poly]
  exact marked_zero P b hk j

theorem poly_only (z : Index I ι → ℂ)
    (hz : ∀ j, MvPolynomial.eval z (poly P b D.w j) = 0)
    (hk : D.normal P.u P.v ≠ 0) : z = marked P := by
  refine same_root P b z (marked P) ?_ (marked_zero P b hk)
  intro j
  rw [← eval_poly]
  exact hz j

theorem polynomial_readback (hk : D.normal P.u P.v ≠ 0)
    (f : MvPolynomial (Index I ι) ℂ →ₐ[ℂ] S)
    (hz : ∀ j, f (poly P b D.w j) = 0) (p : MvPolynomial (Index I ι) ℂ) :
    f p = algebraMap ℂ S (MvPolynomial.eval (marked P) p) := by
  have h : f ∘ MvPolynomial.X = algebraMap ℂ S ∘ marked P := by
    apply (universal P b hk _).mp
    intro j
    rw [← map_rows]
    exact hz j
  let e := (Algebra.ofId ℂ S).comp (MvPolynomial.aeval (R := ℂ) (marked (ι := ι) P))
  have he : e ∘ MvPolynomial.X = algebraMap ℂ S ∘ marked P := by
    funext j
    simp only [e, Function.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X,
      Algebra.ofId_apply]
  have hf : f = e :=
    (MvPolynomial.aeval_unique f).trans
      ((congrArg (MvPolynomial.aeval (R := ℂ)) (h.trans he.symm)).trans
        (MvPolynomial.aeval_unique e).symm)
  exact DFunLike.congr_fun hf p

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
