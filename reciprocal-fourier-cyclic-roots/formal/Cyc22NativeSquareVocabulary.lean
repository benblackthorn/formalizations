module

import Cyc22Shared93MatrixReadback
public import Cyc22RectNumberGeometry
public import Cyc22EraseOriginalTermGeometry

public section

open scoped BigOperators Classical

namespace Cyc22.Rect

namespace Grading

open Cyc22.Shared93 Cyc22.Shared93.Dual Cyc22.Shared93.Orbit Cyc22.GapThree
open Cyc22.GapTwo.LocalRoute
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt

/-- Width-free form of the two ordered capacity tests. -/
@[expose] def fitsBoth (p : Cell) : Prop :=
  high p.1+shared p.2 ≤ max p.1.card p.2.card ∧
  high p.2+shared p.1 ≤ max p.1.card p.2.card

theorem fits_swap (p : Cell) : fitsBoth p.swap ↔ fitsBoth p := by
  change (high p.2+shared p.1 ≤ max p.2.card p.1.card ∧
    high p.1+shared p.2 ≤ max p.2.card p.1.card) ↔ _
  rw [max_comm]
  exact and_comm

theorem fits_order {p : Cell} (h : p.1.card≤p.2.card) :
    fitsBoth p ↔ capacity p := by
  unfold fitsBoth capacity
  rw [max_eq_right h]

/-- Pairs satisfying both grading constraints with equal side sizes. -/
noncomputable def squares : Finset Cell :=
  Finset.univ.filter fun p => fitsBoth p ∧ p.1.card=p.2.card

theorem squares_read (p : Cell) : p ∈ squares ↔ fitsBoth p ∧ p.1.card = p.2.card := by
  simp only [squares, Finset.mem_filter, Finset.mem_univ, true_and]

/-- These are the connector's own ordered terms on U=J and V=Iᶜ.
No reflection is inserted here. -/
@[expose] noncomputable def contribution (q : ℂ) (p : Cell) : ℤ :=
  defectTerm q p.1 p.2

/-- Both sides retain the actual pair (U,V)=(J,Iᶜ) and use the
same positive Fourier matrix. The identity is valid even on empty shores. -/
theorem same_pair (q : ℂ) (p : Cell) :
    contribution q p = Orbit.signed q p := by
  rw [Orbit.signed_eq]
  unfold contribution Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.defectTerm
  rw [Orbit.block_subFourier]

namespace Over

theorem same_sum (q : ℂ) (t : Finset Cell) :
    (∑ p∈t,contribution q p) = ∑ p∈t,Orbit.signed q p :=
  Finset.sum_congr rfl fun p _ => same_pair q p

end Over

end Grading

end Cyc22.Rect
