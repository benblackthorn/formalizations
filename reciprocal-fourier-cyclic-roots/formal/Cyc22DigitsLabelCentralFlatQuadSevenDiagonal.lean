module

public import Cyc22DigitsLabelCentralFlatQuadSevenGuarded
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

/-- Nonzero leading entry and matching signed relations among diagonal data. -/
abbrev Diagonal (u : Tapes) :=
  u 0 1 ≠ 0 ∧ u 0 2 = u 0 1 ∧ u 2 0 = -(u 0 1)

/-- Sum of admissible moving counts over complementary nonzero parameters. -/
abbrev diagonalQuote (u : Tapes) :=
  ∑ a ∈ units11, if (1-a) ∈ units11 then (movePoints u a (1-a)).card else 0

theorem diagonal_eq {u : Tapes} (h : Diagonal u) (a d : F) :
    a*u 0 1 + d*u 0 2 + u 2 0 = 0 ↔ d = 1-a := by
  have he : a*u 0 1 + d*u 0 2 + u 2 0 = (d-(1-a))*u 0 1 := by
    rw [h.2.1,h.2.2]
    ring
  rw [he,mul_eq_zero,or_iff_left h.1,sub_eq_zero]

theorem diagonal_cost {u : Tapes} (h : Diagonal u) :
    moveCost u = diagonalQuote u := by
  rw [reprice_shift]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold movingGuard
  simp only [diagonal_eq h]
  exact Finset.sum_ite_eq' units11 (1-a) (fun d => (movePoints u a d).card)

theorem regular_price (g : Sheet) (e : Entry) (v : Block)
    (hr : recorded g 0 = v) (hn : Low.bracket g.d g.j id ≠ 0)
    (ho : stillQuote v 1 ≤ e.one) (ht : stillQuote v 2 ≤ e.two) : Paid g e where
  one := by rw [hr,reprice]; exact ho
  two := by rw [hr,reprice]; exact ht
  move := fun hz => False.elim (hn hz)

theorem free_price (g : Sheet) (e : Entry) (u : Tapes)
    (hr : recorded g = u) (hd : Diagonal u)
    (ho : stillQuote (u 0) 1 ≤ e.one) (ht : stillQuote (u 0) 2 ≤ e.two)
    (hm : diagonalQuote u ≤ e.shifted) (hf : e.shifted = 0 ∨ g.fixed) : Paid g e where
  one := by rw [congrFun hr 0,reprice]; exact ho
  two := by rw [congrFun hr 0,reprice]; exact ht
  move := by
    intro _
    rw [hr,diagonal_cost hd]
    exact ⟨hm,hf⟩

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
