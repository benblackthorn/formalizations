module

public import RFFibreCharacter
public import RFSVBasisLengths

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι κ : Type*} {F : ι → MvPolynomial ι ℂ} {G : κ → MvPolynomial κ ℂ}

namespace Pair

variable (e : Pair F G) (p : solutions F) (q : solutions G)

/-- The actual local ring equivalence reads every polynomial by
the same pullback as in the two original quotients. -/
theorem stalks (h : e.Matches p q) :
    ∃ d : PointFactor G q.val ≃ₐ[ℂ] PointFactor F p.val,
      ∀ (f : MvPolynomial κ ℂ) (g : MvPolynomial ι ℂ), e.pull (cls G f) = cls F g →
        d (localClass G q.val f) = localClass F p.val g := by
  obtain ⟨a, ha⟩ := localization F p
  obtain ⟨b, hb⟩ := localization G q
  refine ⟨(b.trans (e.localPull p q h)).trans a.symm, ?_⟩
  intro f g he
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hb, localPull_at, he, ← ha,
    AlgEquiv.symm_apply_apply]

theorem transfer (h : e.Matches p q) (hfin : Module.Finite ℂ (PointFactor G q.val)) :
    Module.Finite ℂ (PointFactor F p.val) ∧
      FreeBasis.pointLength F p.val = FreeBasis.pointLength G q.val := by
  let : Module.Finite ℂ (PointFactor G q.val) := hfin
  obtain ⟨d, _⟩ := e.stalks p q h
  exact ⟨Module.Finite.equiv d.toLinearEquiv, d.toLinearEquiv.finrank_eq.symm⟩

end Pair

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
