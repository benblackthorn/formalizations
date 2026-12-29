module

public import RFT41OrdinaryCover

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s t : Set E}

theorem bouquet_tame {H : Set E} (m : OpenMV H) (hc : Convex ℝ H) (hs : Bouquet s) :
    ∀ u : Set E, IsOpen u → Convex ℝ u → Tame (H ∩ (s ∩ u) : Set E) := by
  induction hs with
  | basic _ h =>
    intro u _ hu
    exact (convex_chi _ (hc.inter (h.inter hu))).1
  | @attach p q hp ho hq ih =>
    intro u hou hu
    rw [Set.union_inter_distrib_right]
    have ha := hp.piece.meet (.basic hou hu)
    have hb : Piece (q ∩ u) := .basic (ho.inter hou) (hq.inter hu)
    refine (on_piece_union m ha hb (ih u hou hu)
      (convex_chi _ (hc.inter (hq.inter hu))).1 ?_).1
    rw [Set.inter_assoc]
    exact ih _ (hou.inter (ho.inter hou)) (hu.inter (hq.inter hu))

theorem piece_tame {H : Set E} (m : OpenMV H) (hc : Convex ℝ H) (hs : Piece s) :
    Tame (H ∩ s : Set E) := by
  have h := bouquet_tame m hc hs.bouquet Set.univ isOpen_univ convex_univ
  rwa [Set.inter_univ] at h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
