module

import RFT41C14Select
public import Cyc22SquareTenTrisets
public import Cyc22SquareTenLower

public section

open RF.CyclicRootRoles.At22 renaming G → Site22
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z
open RF.T41.Fourteen.Newton renaming opp → other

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
namespace Residue

theorem off_side (V : Finset Site22) (k : Bool) :
    V = ocean k (Split.layer V k) (Split.layer V (!k)) := by
  change V = Frame.put k ((Split.layer V k)ᶜ,Split.layer V (!k))
  ext i
  rcases positions k i with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [← Split.in_layer, long_at]
    simp
  · rw [← Split.in_layer, short_at]

theorem low_side (V : Finset Site22) :
    ∃ (k : Bool) (M N : Finset Z), V = ocean k M N ∧ M.card≤N.card := by
  rcases le_total (Split.layer V false).card (Split.layer V true).card with h|h
  · exact ⟨false,_,_,off_side V false,h⟩
  · exact ⟨true,_,_,off_side V true,h⟩

theorem switch_side (k : Bool) (M N : Finset Z) :
    ocean k M N = ocean (!k) N M := by
  let A : Finset Frame.K := M
  let B : Finset Frame.K := N
  change Frame.put k (Aᶜ,B) = Frame.put (!k) (Bᶜ,A)
  ext i
  rcases positions k i with ⟨t,rfl⟩|⟨t,rfl⟩ <;>
    simp only [←Split.in_layer,Frame.read_bit,compl_compl,ite_true,
      ite_eq_right (other k),ite_eq_right (Ne.symm (other k))]

theorem complement_size {S : Finset Z} (n : S.card ≤ 11) :
    11 - (Sᶜ).card = S.card := by
  rw [Finset.card_compl,show Fintype.card Z=11 by decide]
  omega

theorem lay (V : Finset Site22) (s : V.card=10) :
    ∃ (k : Bool) (M N : Finset Z), V = ocean k M N ∧ M.card=low V ∧
      M.card+N.card=10 ∧ (M ∩ N).card=shared V := by
  obtain ⟨k,M,N,eq,small⟩ := low_side V
  subst V
  have cap : M.card ≤ 11 := by
    have u := Finset.card_le_univ M
    rwa [show Fintype.card Z=11 by decide] at u
  obtain ⟨_,m,n⟩ := layer_read (ocean k M N)
  obtain ⟨f,g,l⟩ := Frame.put_sizes k (Mᶜ,N)
  have one : 11 - (Mᶜ).card = M.card := complement_size cap
  have both : N \ Mᶜ = M ∩ N := by ext; simp [and_comm]
  change (ocean k M N).card = 11 - (Mᶜ).card + N.card at f
  have gl : low (ocean k M N) = min (11 - (Mᶜ).card) N.card := m.trans g
  have ll : shared (ocean k M N) = (N \ Mᶜ).card := n.trans l
  rw [one] at f gl
  rw [min_eq_left small] at gl
  rw [both] at ll
  exact ⟨k,M,N,rfl,gl.symm,f.symm.trans s,ll.symm⟩

theorem lay_row (U : Finset Site22) (s : U.card=10) :
    ∃ (r : Bool) (P Y : Finset Z),
      U = Frame.put r (P,Y) ∧ Y.card=low U ∧ P.card=low U+1 := by
  obtain ⟨k,Y,X,eq,small,both,_⟩ := lay U s
  refine ⟨!k,Xᶜ,Y,eq.trans (switch_side k Y X),small,?_⟩
  rw [Finset.card_compl,show Fintype.card Z=11 by decide]
  omega

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
