module

public import RFT41CaptureWindow
public import RFDeletionConstancy
import Mathlib.Analysis.Normed.Field.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Filter Topology Decone Loss Deletion Compactness Fibre Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

theorem conserve_centre (hd : rows L (Finset.univ.erase d) = ⊤)
    (hj : P.j ≠ d) (hn : L d ≠ 0) (hf : Module.Finite ℂ (CoordRing (ProductPencil.centre P d))) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, Good L (weights P d ε) ∧
      Module.Finite ℂ (P.Scheme (weights P d ε)) ∧
      finrank ℂ (P.Scheme (weights P d ε)) = finrank ℂ (CoordRing (ProductPencil.centre P d)) := by
  let : Module.Finite ℂ (CoordRing (ProductPencil.centre P d)) := hf
  have hc := AllRoots.conserve _ _ (captures P d hd hj hn)
  filter_upwards [hc, moved_good hd hj, away_event] with ε hε hg he
  let e := pull P d hj he
  refine ⟨hg, ?_, e.toLinearEquiv.finrank_eq.symm.trans hε.2⟩
  let : Module.Finite ℂ (CoordRing (moving P d ε)) := hε.1
  exact Module.Finite.equiv e.toLinearEquiv

/-- The entire one-coordinate central algebra, not its reduced support,
recovers the original length at every good weight. -/
theorem good_length (hd : rows L (Finset.univ.erase d) = ⊤)
    (hj : P.j ≠ d) (hn : ∀ i, L i ≠ 0) (hf : Module.Finite ℂ (CoordRing (ProductPencil.centre P d)))
    {w : I → ℂ} (hw : Good L w) :
    Module.Finite ℂ (P.Scheme w) ∧
      finrank ℂ (P.Scheme w) = finrank ℂ (CoordRing (ProductPencil.centre P d)) := by
  obtain ⟨ε, hg, _, he⟩ := (conserve_centre P d hd hj (hn d) hf).exists
  obtain ⟨hm, _, h⟩ := same_length P hn hw hg
  exact ⟨hm, h.trans he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
