module

public import Cyc22PaleyBandEightFifthFill
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable {K H N S T : Keys} {e f y z : F}

theorem Selection.actual (s : Selection e S) (y : F) :
    (move y (vacant e S) ∪ move y S)ᶜ = move y (layer5 e) := by
  ext x
  rw [Finset.mem_compl,Finset.mem_union,at_move,at_move,at_move,← s.large,
    Finset.mem_compl,Finset.mem_union]

theorem SignPair.plus (v : SignPair H N y e) (s : Sides K H N) :
    (H ∪ N)ᶜ = move y (layer5 e) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [at_move,mem_layer5]
    exact v.2.2.1 x hx
  · rw [move_card,layer5_card v.2.1,s.column.1]

theorem SignPair.selection (v : SignPair H N y e) (s : Sides K H N) :
    ∃ S : Keys, Selection e S ∧ H = move y (vacant e S) ∧ N = move y S := by
  have hn : N = move y (move (-y) N) := (moved_back y N).symm
  have hs : Selection e (move (-y) N) := by
    refine ⟨v.2.1,?_,by rw [move_card,s.minus]⟩
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    rw [mem_layer5,show -y+x=x-y by ring]
    exact v.2.2.2 _ hx
  refine ⟨_,hs,?_,hn⟩
  have hh := (v.plus s).trans (hs.actual y).symm
  rw [← hn] at hh
  have hd := move_apart (z := y) hs.disjoint
  rw [← hn] at hd
  have hu := congrArg (fun L : Keys => (L ∪ N)ᶜ) hh
  simpa only [omitted s.apart,omitted hd] using hu

theorem Selection.recover_center (s : Selection e S) (t : Selection f T)
    (hh : move y (vacant e S) = move z (vacant f T))
    (hn : move y S = move z T) : y = z ∧ e = f ∧ S = T := by
  have ha := s.actual y
  rw [hh,hn,t.actual z] at ha
  have hc := shift_sum z t.sign
  rw [ha,shift_sum y s.sign] at hc
  have hy : y = z := mul_left_cancel₀ (show (5:F) ≠ 0 by decide) hc
  subst z
  have hv := move_inj ha
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < (layer5 f).card by rw [layer5_card t.sign]; decide)
  have hx' := mem_layer5.mp hx
  rw [hv] at hx
  exact ⟨rfl,(mem_layer5.mp hx).symm.trans hx',move_inj hn⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
