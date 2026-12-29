module

public import RFT41OrdinaryOpenLaw

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s t : Set E}

/-- A finite union of open convex patches, with one patch adjoined last. -/
inductive Bouquet : Set E → Prop
  | basic {s : Set E} : IsOpen s → Convex ℝ s → Bouquet s
  | attach {s u : Set E} : Bouquet s → IsOpen u → Convex ℝ u → Bouquet (s ∪ u)

theorem Bouquet.piece (h : Bouquet s) : Piece s := by
  induction h with
  | basic ho hc => exact .basic ho hc
  | attach _ ho hc ih => exact .join ih (.basic ho hc)

theorem Bouquet.join (hs : Bouquet s) (ht : Bouquet t) : Bouquet (s ∪ t) := by
  induction ht with
  | basic ho hc => exact .attach hs ho hc
  | attach _ ho hc ih =>
    rw [← Set.union_assoc]
    exact .attach ih ho hc

theorem Bouquet.cap (hs : Bouquet s) (ho : IsOpen t) (hc : Convex ℝ t) :
    Bouquet (s ∩ t) := by
  induction hs with
  | basic ha hb => exact .basic (ha.inter ho) (hb.inter hc)
  | attach _ ha hb ih =>
    rw [Set.union_inter_distrib_right]
    exact .attach ih (ha.inter ho) (hb.inter hc)

theorem Bouquet.meet (hs : Bouquet s) (ht : Bouquet t) : Bouquet (s ∩ t) := by
  induction ht with
  | basic ho hc => exact hs.cap ho hc
  | attach _ ho hc ih =>
    rw [Set.inter_union_distrib_left]
    exact ih.join (hs.cap ho hc)

theorem Piece.bouquet (h : Piece s) : Bouquet s := by
  induction h with
  | basic ho hc => exact .basic ho hc
  | join _ _ a b => exact a.join b
  | meet _ _ a b => exact a.meet b

theorem Piece.open_set (h : Piece s) : IsOpen s := by
  induction h with
  | basic ho _ => exact ho
  | join _ _ a b => exact a.union b
  | meet _ _ a b => exact a.inter b

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
