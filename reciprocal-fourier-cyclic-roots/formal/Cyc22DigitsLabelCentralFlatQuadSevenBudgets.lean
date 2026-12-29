module

public import Cyc22DigitsLabelCentralFlatQuadSevenShelves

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

/-- The two steady budgets are checked independently. On a
moving sheet the negation guard is needed unless the check
gives a zero budget for all shifts. -/
structure Paid (g : Sheet) (e : Entry) : Prop where
  one : stillCost (recorded g 0) 1 ≤ e.one
  two : stillCost (recorded g 0) 2 ≤ e.two
  move : Low.bracket g.d g.j id = 0 →
    moveCost (recorded g) ≤ e.shifted ∧ (e.shifted = 0 ∨ g.fixed)

theorem Paid.surcharge (h : Paid g e) : (sliding g).card ≤ e.shifted := by
  unfold sliding
  split
  · rename_i hz
    exact (slide_bound g).trans (h.move hz).1
  rw [Finset.card_empty]
  exact Nat.zero_le _

theorem Paid.slopes (h : Paid g e) (p : Permit g L M 1) : g.fixed := by
  have hh := sliding_seat p
  have hp : 0 < e.shifted := lt_of_lt_of_le (Finset.card_pos.mpr ⟨_,hh⟩) h.surcharge
  rcases p.2.2.1 with h₀|h₁
  · exact False.elim (one_ne_zero h₀.1)
  exact (h.move h₁.2).2.resolve_left (ne_of_gt hp)

theorem Paid.ceiling (h : Paid g e) : (shelf g).card ≤ e.cost := by
  have h₁ := (span_bound g 1).trans h.one
  have h₂ := (span_bound g 2).trans h.two
  have hh := (Finset.card_union_le (spanOf g 1) (spanOf g 2)).trans (Nat.add_le_add h₁ h₂)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hh h.surcharge)

theorem place_seat (p : Permit g L M δ) : seatOf g L M δ ∈ shelf g := by
  rcases p.2.2.1 with ⟨hz,hq⟩|⟨hz,_⟩
  · subst δ
    have hh := steady_seat p
    apply Finset.mem_union.mpr
    left
    rcases hq with hq|hq
    · rw [hq] at hh
      exact Finset.mem_union.mpr (.inl hh)
    rw [hq] at hh
    exact Finset.mem_union.mpr (.inr hh)
  subst δ
  exact Finset.mem_union.mpr (.inr (sliding_seat p))

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
