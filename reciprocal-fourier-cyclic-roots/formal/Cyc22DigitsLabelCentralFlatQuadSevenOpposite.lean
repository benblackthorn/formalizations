module

public import Cyc22DigitsLabelCentralFlatQuadSevenJets

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {A B : Signal} {h j : F}

/-- Moving a double to a positive singleton keeps all negative
singletons and all holes. Only the double group changes. -/
theorem double_change (hj : j ∈ J \ D) (hd : h ∉ D) :
    nodes D (exchange J j h) = nodes D J ∧
    D \ exchange J j h = D \ J ∧
    exchange J j h \ D = exchange (J \ D) j h := by
  have hj' := (Finset.mem_sdiff.mp hj).2
  constructor
  · rw [nodes,nodes,Finset.inter_comm D,off_inter hj' hd,Finset.inter_comm]
  constructor <;> ext v <;>
    simp only [exchange,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase] <;> grind

theorem two_no_extra (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hh : h ∉ J) (hd : h ∉ D)
    (hz : ft q (A-B) h = 0) (hn : (nodes D J).card = 2) : False := by
  have lo := f.lo
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (J \ D).card)
  obtain ⟨jj,jd⟩ := Finset.mem_sdiff.mp hj
  have hm := move_j f jj hh (iff_of_false jd hd)
  have hs := (double_change hj hd).1
  have hn' : (nodes D (exchange J j h)).card = 2 := by rw [hs,hn]
  -- Each call proves the equality of row means from its own two opposite weights.
  have ho := (two_law jet f ⟨A,B,w⟩ hn).2
  have he := (two_law jet hm ⟨A,B,minus_move w hz j⟩ hn').2
  rw [hs,(exchange_sums jj hh).1] at he
  have gap : 2*(h-j)*spread Y = 0 := by
    calc
      _ = ((2*(h+(total J-j))-5*total (nodes D J))*spread Y +
            (2*total D-5*total (nodes D J))*spread T)
          - ((2*total J-5*total (nodes D J))*spread Y +
            (2*total D-5*total (nodes D J))*spread T) := by ring
      _ = 0 := by rw [he,ho,sub_zero]
  have hjh : h ≠ j := fun e => hh (e.symm ▸ jj)
  exact mul_ne_zero (mul_ne_zero (by decide : (2:F) ≠ 0)
    (sub_ne_zero.mpr hjh)) (spread_nonzero f.y) gap

/-- This exchange turns a negative singleton into a hole and a
positive singleton into a double, keeping the same two row signals. -/
theorem singleton_change (hj : j ∈ nodes D J) (hd : h ∉ D) :
    nodes D (exchange J j h) = (nodes D J).erase j ∧
    D \ exchange J j h = insert j (D \ J) ∧
    exchange J j h \ D = insert h (J \ D) := by
  have jd := (Finset.mem_inter.mp hj).1
  refine ⟨?_,?_,?_⟩ <;> ext v <;>
    simp only [nodes,exchange,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert,
      Finset.mem_erase] <;> grind

theorem singleton_law (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hh : h ∉ J) (hd : h ∉ D)
    (hz : ft q (A-B) h = 0) (hn : (nodes D J).card = 3)
    (hj : j ∈ nodes D J) :
    (2*(h+(total J-j))-5*(total (nodes D J)-j))*spread Y +
      (2*total D-5*(total (nodes D J)-j))*spread T = 0 := by
  have jj := (Finset.mem_inter.mp hj).2
  have hs := (singleton_change hj hd).1
  have hn' : (nodes D (exchange J j h)).card = 2 := by
    rw [hs,Finset.card_erase_of_mem hj,hn]
  have hj' := (moved_card jj hh).trans f.j
  have hm := from_inter f.y f.t f.d hj' (le_of_eq hn'.symm) (by
    change (nodes D (exchange J j h)).card ≤ 3
    omega)
  have he := (two_law jet hm ⟨A,B,minus_move w hz j⟩ hn').2
  have et : total ((nodes D J).erase j) = total (nodes D J)-j := by
    unfold total
    rw [← Finset.add_sum_erase _ (fun x : F => x) hj]
    ring
  rw [hs,et,(exchange_sums jj hh).1] at he
  exact he

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
