module

import Cyc22TwelveEightPlacements
public import Cyc22PaleyEightNoSpareThreePin

import Mathlib.Data.ZMod.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
  renaming read_pack → pack_separates

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

/-- Only the even row layer and the short column layer are needed
to recover the two signed affine parameters. -/
theorem ticket_inj {p k : Ticket} (a : evenRow p = evenRow k)
    (b : shortKeys p = shortKeys k) : p = k := by
  obtain ⟨y,r⟩ := row_pin.read (by decide) (by decide) p.2.1.ne_zero k.2.1.ne_zero a
  obtain ⟨z,l⟩ := short_pin.read (by decide) (by decide) p.2.2.2.ne_zero k.2.2.2.ne_zero b
  exact Prod.ext y (Prod.ext (Units.ext r) (Prod.ext z (Units.ext l)))

theorem different (p k : Ticket) : shortKeys p ≠ longKeys k := by
  intro u
  have i := congrArg Finset.card u
  rw [(footprint p).d,(footprint k).c] at i
  exact (by decide : (3:ℕ) ≠ 6) i

theorem injective : Function.Injective mask := by
  rintro ⟨p,b⟩ ⟨k,e⟩ h
  have a := (pack_separates
    (show pack (evenRow p) (oddRow p) = pack (evenRow k) (oddRow k)
      from congrArg (fun v : Masks => v.1) h)).1
  have c := congrArg (fun v : Masks => v.2) h
  cases b <;> cases e
  · have z := pack_separates (show pack (shortKeys p) (longKeys p) =
        pack (shortKeys k) (longKeys k) from c)
    exact Prod.ext (ticket_inj a z.1) rfl
  · have z := pack_separates (show pack (shortKeys p) (longKeys p) =
        pack (longKeys k) (shortKeys k) from c)
    exact False.elim (different p k z.1)
  · have z := pack_separates (show pack (longKeys p) (shortKeys p) =
        pack (shortKeys k) (longKeys k) from c)
    exact False.elim (different k p z.1.symm)
  have z := pack_separates (show pack (longKeys p) (shortKeys p) =
      pack (longKeys k) (shortKeys k) from c)
  exact Prod.ext (ticket_inj a z.2) rfl

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
