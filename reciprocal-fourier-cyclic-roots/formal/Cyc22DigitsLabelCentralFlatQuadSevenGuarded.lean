module

public import Cyc22DigitsLabelCentralFlatQuadSevenAllPaid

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

/-- Reject the whole scalar box when its degree-two test fails.
This discards no point by division and also works for sheet 9,
where both degree-two multipliers vanish. -/
abbrev stillGuard (v : Block) (a d : F) :=
  if a*v 1 + d*v 2 = 0 then (stillPoints v a d).card else 0

/-- Conditional count of moving points under the linear parameter constraint. -/
abbrev movingGuard (u : Tapes) (a d : F) :=
  if a*u 0 1 + d*u 0 2 + u 2 0 = 0 then (movePoints u a d).card else 0

theorem option_key (h : L ∈ options a) : L.q = a := by
  simp only [options,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem still_identity (v : Block) (a d : F) :
    (stillPoints v a d).card = stillGuard v a d := by
  unfold stillGuard
  split
  · rfl
  rename_i bad
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hr
  obtain ⟨hl,hm⟩ := Finset.mem_product.mp hp
  have hz := hf.1
  change r.1.q*v 1 + r.2.q*v 2 = 0 at hz
  rw [option_key hl,option_key hm] at hz
  exact bad hz

theorem moving_identity (u : Tapes) (a d : F) :
    (movePoints u a d).card = movingGuard u a d := by
  unfold movingGuard
  split
  · rfl
  rename_i bad
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hr
  obtain ⟨hl,hm⟩ := Finset.mem_product.mp hp
  have hz := hf.1
  change r.1.q*u 0 1 + r.2.q*u 0 2 + 0 + u 2 0 = 0 at hz
  rw [option_key hl,option_key hm,add_zero] at hz
  exact bad hz

/-- Sum of stationary counts over nonzero second parameters. -/
abbrev stillQuote (v : Block) (a : F) :=
  ∑ d ∈ units11, stillGuard v a d

/-- Sum of moving counts over pairs of units. -/
abbrev movingQuote (u : Tapes) :=
  ∑ a ∈ units11, ∑ d ∈ units11, movingGuard u a d

theorem reprice (v : Block) (a : F) : stillCost v a = stillQuote v a :=
  Finset.sum_congr rfl fun d _ => still_identity v a d

theorem reprice_shift (u : Tapes) : moveCost u = movingQuote u :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => moving_identity u a d

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
