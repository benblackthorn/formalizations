module

public import RFT41OrdinaryArrange
public import RFT41OrdinarySum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- Ordinary valuation on an affine gauge section of ambient open
patches. The base identifies convex sections, not closed-cell weights. -/
structure ChartLaw (v : Set E → ℤ) : Prop where
  openPart : OpenLaw v
  convex : ∀ s : Set E, IsOpen s → Convex ℝ s → v s = hit (flat L j ∅ ∩ s)

variable {v : Set E → ℤ}

omit [Fintype I] in
theorem recur (hv : OpenLaw v) (K : Finset I) (i : I) (s : Set E) (hs : Piece s) :
    v (away L (insert i K) s) =
      quad (fun a => v (away L K a)) s (realCut (L i)) (imagCut (L i)) := by
  rw [away_insert, quad_open hv (away_piece L K hs) (real_cont _) (imag_cont _)]
  simp only [quad, away_mix]

omit [Fintype I] in
theorem measure (hv : ChartLaw L j v) (K : Finset I) (s : Set E)
    (ho : IsOpen s) (hc : Convex ℝ s) :
    v (away L K s) = affineSum L j K s := by
  induction K using Finset.induction_on generalizing s with
  | empty =>
    rw [away_empty, hv.convex s ho hc]
    simp [affineSum]
  | @insert i K hi ih =>
    have opp : IsOpen (low (realCut (L i))) := isOpen_lt (real_cont _) continuous_const
    have opq : IsOpen (high (realCut (L i))) := isOpen_lt continuous_const (real_cont _)
    have opr : IsOpen (low (imagCut (L i))) := isOpen_lt (imag_cont _) continuous_const
    have ops : IsOpen (high (imagCut (L i))) := isOpen_lt continuous_const (imag_cont _)
    have cp := low_convex (realCut (L i))
    have cq := high_convex (realCut (L i))
    have cr := low_convex (imagCut (L i))
    have cs := high_convex (imagCut (L i))
    rw [affine_insert L j hi s ho hc, recur L hv.openPart K i s (.basic ho hc)]
    unfold quad
    dsimp only
    rw [ih _ (ho.inter opp) (hc.inter cp), ih _ (ho.inter opq) (hc.inter cq),
      ih _ (ho.inter opr) (hc.inter cr), ih _ (ho.inter ops) (hc.inter cs),
      ih _ ((ho.inter opp).inter opr) ((hc.inter cp).inter cr),
      ih _ ((ho.inter opp).inter ops) ((hc.inter cp).inter cs),
      ih _ ((ho.inter opq).inter opr) ((hc.inter cq).inter cr),
      ih _ ((ho.inter opq).inter ops) ((hc.inter cq).inter cs)]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
