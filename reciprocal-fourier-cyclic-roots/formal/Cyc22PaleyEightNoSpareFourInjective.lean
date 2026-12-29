module

import Cyc22TwelveEightPlacements
public import Cyc22PaleyEightNoSpareFourCodes

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming canonicalSkewStep_nonzero → ray_ne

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

namespace FourCut

/-- The omitted row keys and even row layer recover the ordered
scale; the complementary frequency quartet recovers the origin. -/
theorem recover_tag (p : Tag) :
    (coord p.1).m = tot (missing (rowX p) (rowY p))/3 ∧
    (coord p.1).a = tot (rowX p)-4*(coord p.1).m ∧
    (coord p.1).u = tot ((wide p)ᶜ)/4 := by
  have n := literal_normal (ray_ne p.2)
  apply chart_recovery (coord p.1) (tagged_frame p)
  · rw [rowX,rowY,pull_send,pull_send]
    exact n.m0
  · rw [wide,pull_send]
    exact n.w0
  rw [rowX,pull_send]
  decide

theorem tag_inj {p l : Tag} (x : rowX p = rowX l) (y : rowY p = rowY l)
    (c : wide p = wide l) (d : thin p = thin l) : p = l := by
  obtain ⟨m,a,u⟩ := recover_tag p
  obtain ⟨n,b,v⟩ := recover_tag l
  have s : (coord p.1).m = (coord l.1).m := by rw [m,n,x,y]
  have t : (coord p.1).a = (coord l.1).a := by rw [a,b,x,s]
  have w : (coord p.1).u = (coord l.1).u := by rw [u,v,c]
  have z : p.1 = l.1 := Prod.ext s (Prod.ext (Units.ext t) w)
  refine Prod.ext z (ray_unique ?_)
  unfold thin at d
  rw [z] at d
  have e := congrArg (pullKeys (coord l.1).col) d
  rwa [pull_send,pull_send] at e

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
  renaming read_pack → pack_separates

/-- There is no row-swap quotient. The seven-key column parity
is read off the labelled mask, not assigned after counting. -/
theorem label_inj : Function.Injective label := by
  rintro ⟨p,b⟩ ⟨l,k⟩ e
  obtain ⟨x,y⟩ := pack_separates
    (show pack (rowX p) (rowY p) = pack (rowX l) (rowY l)
      from congrArg (fun z : Masks => z.1) e)
  have m := congrArg (fun z : Masks => z.2) e
  cases b <;> cases k
  · obtain ⟨d,c⟩ := pack_separates
      (show pack (thin p) (wide p) = pack (thin l) (wide l) from m)
    exact Prod.ext (tag_inj x y c d) rfl
  · have n := pack_separates
      (show pack (thin p) (wide p) = pack (wide l) (thin l) from m)
    have v := congrArg Finset.card n.1
    rw [(tagged_frame p).d,(tagged_frame l).c] at v
    omega
  · have n := pack_separates
      (show pack (wide p) (thin p) = pack (thin l) (wide l) from m)
    have v := congrArg Finset.card n.1
    rw [(tagged_frame p).c,(tagged_frame l).d] at v
    omega
  obtain ⟨c,d⟩ := pack_separates
    (show pack (wide p) (thin p) = pack (wide l) (thin l) from m)
  exact Prod.ext (tag_inj x y c d) rfl

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
