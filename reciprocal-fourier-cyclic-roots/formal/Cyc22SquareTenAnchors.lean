module

public import Cyc22SquareTenAlign

public section

open RF.CyclicRootRoles.At22 renaming G → Site22
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open Cyc22.LengthInterface.Boundary
namespace Residue

theorem normalizeApart {V : Finset Site22} (s : V.card=10) (z : shared V=0) :
    ∃ (k : Bool) (u : Z) (M N : Finset Z), V=translated k u M N ∧
      M.card=low V ∧ Apart M N := by
  obtain ⟨k,S,T,v,m,total,rep⟩ := lay V s
  have size := gaps_size S T total
  rw [rep,z] at size
  obtain ⟨u,miss⟩ := Finset.card_eq_one.mp size
  obtain ⟨M,sm,mc⟩ := recover (u,0) S
  obtain ⟨N,tn,_⟩ := recover (u,0) T
  refine ⟨k,u,M,N,?_,mc.trans m,?_,?_⟩
  · rw [v,←shore_eq,sm,tn]
  · apply anchored u
    rw [←push_gaps,sm,tn,miss]
  · have eq : push (u,0) (M ∩ N) = ∅ := by
      rw [←push_both,sm,tn]
      exact Finset.card_eq_zero.mp (rep.trans z)
    apply Finset.image_injective (Frame.affine_inj (u,0))
    erw [Finset.image_empty]
    exact eq

theorem normalizeRepeat {V : Finset Site22} (s : V.card=10) (z : shared V=1) :
    ∃ (k : Bool) (u : Z) (M N : Finset Z) (d e : Z), V=translated k u M N ∧
      M.card=low V ∧ Overlap M N d e := by
  obtain ⟨k,S,T,v,m,total,rep⟩ := lay V s
  obtain ⟨u,twin⟩ := Finset.card_eq_one.mp (rep.trans z)
  obtain ⟨M,sm,mc⟩ := recover (u,0) S
  obtain ⟨N,tn,nc⟩ := recover (u,0) T
  have common : M ∩ N = {0} := by
    apply anchored u
    rw [←push_both,sm,tn,twin]
  have count := gaps_size M N (by rw [mc,nc,total])
  rw [common,Finset.card_singleton] at count
  obtain ⟨d,e,de,gap⟩ := Finset.card_eq_two.mp count
  refine ⟨k,u,M,N,d,e,?_,mc.trans m,gap,common,de⟩
  rw [v,←shore_eq,sm,tn]

theorem restore_bits {M N : Finset Z} (c : Classes M N) (k : Bool) (u : Z) :
    ∃ b : Bool, translated k u M N = Frame.put b (Frame.move (u,0) splitZero) := by
  obtain ⟨b,e⟩ := c.bits k
  refine ⟨b,?_⟩
  have both := congrArg (Gate.move (drift u)) e
  erw [ocean,shift,shift] at both
  exact both

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
