module

public import BHP3FrameActual

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

public section

/- Free positions have a target first, a source second. The pair
condition is a proposed family of commuting matrices, not an assumption
that every matrix in the centralizer must have this support. -/
namespace BHP3Rect.Paired
open Spectrum

/-- Scalar eigenvalue label, forgetting which copy of a repeated line was used. -/
@[expose] def stripe : Solo → Unit ⊕ Fin 4
  | .inl _ => .inl ()
  | .inr (k,_) => .inr k

/-- The power of two and type that determine the triple matrix. -/
@[expose] def lane (w : Wave) : Fin 4 × Bool := (w.1,kind w.2)

/-- Scalar-coordinate pairs carrying the same eigenvalue label. -/
abbrev Thin := {p : Solo × Solo // stripe p.1 = stripe p.2}
/-- Ordered frequency pairs having the same power of two and the same triple type. -/
abbrev Thick := {p : Wave × Wave // lane p.1 = lane p.2}
/-- One coefficient per scalar pair and three per matching triple pair. -/
abbrev Marks := Thin ⊕ (Thick × Fin 3)
/-- One parameter per scalar pair or matching triple pair for simultaneous commutation. -/
abbrev Color := Thin ⊕ Thick

/-- Number of single labels in the same stripe, one at the center and two elsewhere. -/
private def width : Solo → ℕ
  | .inl _ => 1
  | .inr _ => 2

private theorem thin_row (i : Solo) :
    (∑ j : Solo, if stripe i = stripe j then (1 : ℕ) else 0) = width i := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Finset.sum_comm]
  rcases i with (a|⟨k,b⟩) <;> simp [stripe,width]

private theorem thick_row (i : Wave) :
    (∑ j : Wave, if lane i = lane j then (1 : ℕ) else 0) =
      if kind i.2 then 2 else 4 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sum_type]
  rcases i with ⟨k,p|q⟩ <;> simp [lane,kind,show Fintype.card Bits = 4 by decide]

theorem thin_card : Fintype.card Thin = 17 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [thin_row]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp [width]

theorem thick_card : Fintype.card Thick = 80 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [thick_row]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sum_type]
  simp [kind,show Fintype.card Bits = 4 by decide]

theorem marks_card : Fintype.card Marks = 257 := by
  rw [Fintype.card_sum, Fintype.card_prod, thin_card, thick_card, Fintype.card_fin]

theorem color_card : Fintype.card Color = 97 := by
  rw [Fintype.card_sum, thin_card, thick_card]

end BHP3Rect.Paired
