module

public import Cyc22DigitsLabelCentralFlatQuadSevenBudgets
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

variable {e : Entry} {i : Fin 15}

/-- Requirement that every entry in each of the fifteen bills meets its cost test. -/
abbrev Funded := ∀ i : Fin 15, ∀ e ∈ bills i, Paid (e.toSheet i) e

/-- Union of the candidate sets attached to one bill. -/
abbrev portfolio (i : Fin 15) := (bills i).biUnion fun e => shelf (e.toSheet i)

/-- Union of all candidates in the fifteen portfolios. -/
abbrev library := Finset.univ.biUnion portfolio

/-- This is an upper bound even when an image identifies seats.
We never require injectivity in the upper direction. -/
theorem budget (h : Funded) : library.card ≤ 49 := by
  rw [← cost_only]
  unfold library
  apply le_trans Finset.card_biUnion_le
  refine Finset.sum_le_sum fun i _ => ?_
  unfold portfolio
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun e he => (h i e he).ceiling)

theorem all_bought (h : Funded) : Purchases sheets library := by
  intro g hg L M δ p
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨e,he,place_seat p⟩⟩,?_⟩
  rintro rfl
  exact (h i e he).slopes p

theorem upper_if_paid (h : Funded) (jet : Low.Jets q) (law : Law q) : Upper q :=
  upper_on_sheets jet law (all_bought h) (budget h)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
