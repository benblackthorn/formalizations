module

public import Cyc22DigitsLabelCentralFlatQuadSevenThreePrices
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

variable {g : Sheet} {G : Finset Sheet} {L M : Triple} {δ : F}

/-- Candidate read from a sheet, displacement and pair of moment triples. -/
abbrev readPair (g : Sheet) (δ : F) (p : Triple × Triple) :=
  seatOf g p.1 p.2 δ

/-- Stationary candidates obtained by varying the second unit parameter. -/
abbrev spanOf (g : Sheet) (a : F) :=
  units11.biUnion fun d => (stillPoints (recorded g 0) a d).image (readPair g 0)

/-- Moving candidates at a fixed first unit parameter. -/
abbrev slideAt (g : Sheet) (a : F) :=
  units11.biUnion fun d => (movePoints (recorded g) a d).image (readPair g 1)

/-- Moving candidates included only when the column bracket vanishes. -/
abbrev sliding (g : Sheet) :=
  if Low.bracket g.d g.j id = 0 then units11.biUnion (slideAt g) else ∅

/-- Stationary candidates at one and two together with the moving candidates. -/
abbrev shelf (g : Sheet) := (spanOf g 1 ∪ spanOf g 2) ∪ sliding g

theorem span_bound (g : Sheet) (a : F) : (spanOf g a).card ≤ stillCost (recorded g 0) a := by
  unfold spanOf stillCost
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

theorem slide_bound (g : Sheet) :
    (units11.biUnion (slideAt g)).card ≤ moveCost (recorded g) := by
  unfold moveCost
  apply le_trans Finset.card_biUnion_le
  refine Finset.sum_le_sum fun a _ => ?_
  unfold slideAt
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

theorem steady_seat (p : Permit g L M 0) :
    seatOf g L M 0 ∈ spanOf g L.q := by
  refine Finset.mem_biUnion.mpr ⟨M.q,(units_read _).mpr p.2.1.1,?_⟩
  refine Finset.mem_image.mpr ⟨(L,M),?_,rfl⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨listed p.1,listed p.2.1⟩,still_pass g L M p⟩

theorem sliding_seat (p : Permit g L M 1) :
    seatOf g L M 1 ∈ sliding g := by
  have hw : Low.bracket g.d g.j id = 0 := by
    rcases p.2.2.1 with h|h
    · exact False.elim (one_ne_zero h.1)
    exact h.2
  rw [sliding,ite_eq_left hw]
  refine Finset.mem_biUnion.mpr ⟨L.q,(units_read _).mpr p.1.1,?_⟩
  refine Finset.mem_biUnion.mpr ⟨M.q,(units_read _).mpr p.2.1.1,?_⟩
  refine Finset.mem_image.mpr ⟨(L,M),?_,rfl⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨listed p.1,listed p.2.1⟩,shifted_pass g L M p⟩

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
