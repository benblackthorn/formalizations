module

public import Cyc22SquareKeelSortFive

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

theorem five_keys {Z : FiveSlots} (h : rising Z) :
    Z.keys.card=5 ∧ Z.i≠Z.j := by
  obtain ⟨ij,jk,kl,lm⟩ := h
  have nij : Z.i≠Z.j := fun e =>
    ne_of_lt (show Z.i.val<Z.j.val by omega) (congrArg ZMod.val e)
  have nik : Z.i≠Z.k := fun e =>
    ne_of_lt (show Z.i.val<Z.k.val by omega) (congrArg ZMod.val e)
  have nil : Z.i≠Z.l := fun e =>
    ne_of_lt (show Z.i.val<Z.l.val by omega) (congrArg ZMod.val e)
  have nim : Z.i≠Z.m := fun e =>
    ne_of_lt (show Z.i.val<Z.m.val by omega) (congrArg ZMod.val e)
  have njk : Z.j≠Z.k := fun e =>
    ne_of_lt (show Z.j.val<Z.k.val by omega) (congrArg ZMod.val e)
  have njl : Z.j≠Z.l := fun e =>
    ne_of_lt (show Z.j.val<Z.l.val by omega) (congrArg ZMod.val e)
  have njm : Z.j≠Z.m := fun e =>
    ne_of_lt (show Z.j.val<Z.m.val by omega) (congrArg ZMod.val e)
  have nkl : Z.k≠Z.l := fun e =>
    ne_of_lt (show Z.k.val<Z.l.val by omega) (congrArg ZMod.val e)
  have nkm : Z.k≠Z.m := fun e =>
    ne_of_lt (show Z.k.val<Z.m.val by omega) (congrArg ZMod.val e)
  have nlm : Z.l≠Z.m := fun e =>
    ne_of_lt (show Z.l.val<Z.m.val by omega) (congrArg ZMod.val e)
  exact ⟨by simp [FiveSlots.keys,nij,nik,nil,nim,njk,njl,njm,nkl,nkm,nlm],nij⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
