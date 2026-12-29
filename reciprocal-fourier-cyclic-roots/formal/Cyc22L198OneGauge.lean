module

public import Cyc22L198MarkedPoint
public import Cyc22L198DegreeInterface

public section

/- One original gauge and its actual marked values. Neither the
   existence of data for every label nor chart coverage is assumed. -/
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
open scoped Classical
open RF.CyclicRootRoles.At22 (zeta atBoundary gVar localUnitLength evaluateAt)
open RF.CyclicRootRoles.At22.FixChart
  (alpha beta speed specialIdeal markedPair boundary_here product_here local_here)
noncomputable section
variable {k : ↥(roster zeta)} {h w a : G → ℂ} (c : Choice zeta k h w)

/-- Marked vector pair with the original normalization on both components. -/
@[expose] def originalPair : RF.CyclicRootRoles.At22.Pair :=
  (fun i => (alpha c)⁻¹ * wave zeta w i,
   Sum.elim (fun i => (beta c)⁻¹ * h i) (fun j => (beta c)⁻¹ * u0 zeta h j))

theorem original_mark {p : special c →ₐ[ℂ] ℂ} (site : Site c p) :
    markedPair c p = originalPair c := by
  apply Prod.ext
  · funext i
    change (alpha c)⁻¹ * p (specialize (base c) (coord c (.time i))) = _
    rw [site.markX]; rfl
  funext m
  rcases m with i | j
  · change (beta c)⁻¹ * p (specialize (base c) (coord c (.first i))) = _
    rw [site.markD]; rfl
  change (beta c)⁻¹ * p (specialize (base c) (coord c (.second j))) = _
  rw [site.markU]; rfl

theorem one_mark (data : radialData zeta k h w a) (b : charge c ≠ 0) :
    atBoundary (speed c) c.L (.inl c.I) (originalPair c) ∧
    localUnitLength (speed c) c.L (.inl c.I) (originalPair c) ∧
    ∃ D : RF.CyclicRootRoles.At22.Ambient,
      MvPolynomial.eval (evaluateAt (originalPair c)) D = 1 ∧
      D * gVar ∈ specialIdeal c := by
  obtain ⟨p, ⟨site, ⟨e, sel⟩⟩, _⟩ :=
    lines_factor c RF.CyclicRootRoles.At22.CompareAtlas.primitive data b
  rw [← original_mark c site]
  exact ⟨boundary_here c site sel, local_here c site sel, product_here c site sel⟩

end
end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
