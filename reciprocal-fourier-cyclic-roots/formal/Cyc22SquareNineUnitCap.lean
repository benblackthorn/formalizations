module

public import Cyc22SquareNineUnitInterpolation
public import Cyc22SquareLayer
import Cyc22SquareRankBothGeometry

public section

open RF.CyclicRootRoles.At22 renaming G → Site22
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators Classical

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Decade

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

namespace Residue

/-- Original physical layer data; no width-ten restriction. -/
theorem lay_any (V : Finset Site22) :
    ∃ (k : Bool) (M N : Finset Z), V=ocean k M N ∧ M.card=low V ∧
      M.card+N.card=V.card ∧ (M∩N).card=shared V := by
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
  exact ⟨k,M,N,rfl,gl.symm,f.symm,ll.symm⟩

theorem row_coast_nine (U : Finset Site22) (s : U.card=9) (lo : low U=2) :
    ∃ (r : Bool) (w : Frame.MapKey) (H : Finset Z),
      H.card=4 ∧ U=coast r w H {0,1} := by
  obtain ⟨k,Y,X,eq,small,both,_⟩ := lay_any U
  have sy : Y.card=2 := small.trans lo
  have sx : X.card=7 := by omega
  obtain ⟨w,ey⟩ := locate2 Y sy
  obtain ⟨H,ex,hc⟩ := recover w Xᶜ
  have h : H.card=4 := by
    rw [hc,Finset.card_compl,show Fintype.card Z=11 by decide,sx]
  refine ⟨!k,w,H,h,?_⟩
  calc
    U = ocean (!k) X Y := eq.trans (switch_side k Y X)
    _ = coast (!k) w H {0,1} := by erw [ocean,coast,←ex,ey]; rfl

theorem col_ocean_nine (V : Finset Site22) (s : V.card=9) (lo : low V=4)
    (sh : shared V=0) :
    ∃ (k : Bool) (M N : Finset Z) (d e : Z),
      V=ocean k M N ∧ M.card=4 ∧ M∩N=∅ ∧ d≠e ∧ (M∪N)ᶜ=({d,e}:Finset Z) := by
  obtain ⟨k,M,N,eq,small,both,rep⟩ := lay_any V
  have apart : M∩N=∅ := Finset.card_eq_zero.mp (rep.trans sh)
  have count : ((M∪N)ᶜ).card=2 := by
    have u := Finset.card_union_add_card_inter M N
    rw [rep,sh,add_zero] at u
    rw [Finset.card_compl,show Fintype.card Z=11 by decide]
    omega
  obtain ⟨d,e,de,holes⟩ := Finset.card_eq_two.mp count
  exact ⟨k,M,N,d,e,eq,small.trans lo,apart,de,holes⟩

theorem cover_of_two_holes {M N : Finset Z} {d e : Z}
    (holes : (M∪N)ᶜ=({d,e}:Finset Z)) : Covers M N d e := by
  intro t hd he
  by_contra no
  have h : t∈(M∪N)ᶜ := Finset.mem_compl.mpr (fun mem => no (Finset.mem_union.mp mem))
  rw [holes,Finset.mem_insert,Finset.mem_singleton] at h
  exact h.elim hd he

end Residue

end Decade

open Decade Decade.Residue

/-- Every original admitted width-nine block has at most one rank loss.
The impossible two-loss coordinates were proved at the same supplied root. -/
theorem nine_minor {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (p : Cell) (h : p∈admitted 9 9) : 8≤(block q p.1 p.2).rank := by
  by_contra no
  obtain ⟨b1,b2,b3⟩ := loss_budget hq h
  have r : low p.1=2 := by omega
  have s : low p.2=4 := by omega
  have v : shared p.2=0 := by omega
  obtain ⟨wr,wc⟩ := width_cards h
  have cap := Nat.lt_of_not_ge no
  rw [Orbit.block_subFourier] at cap
  have rev := turn q p (wr.trans wc.symm)
  change (subFourier q p.2 p.1).rank=(subFourier q p.1 p.2).rank at rev
  have deep : (subFourier q p.2 p.1).rank+1<p.1.card := by rw [rev,wr]; omega
  have del := can_delete deep
  obtain ⟨rb,w,H,hH,row⟩ := row_coast_nine p.1 wr r
  obtain ⟨kb,M,N,d,e,col,m,dis,de,holes⟩ := col_ocean_nine p.2 wc s v
  rw [row,col] at del
  have test := sample hq del
  have cover := cover_of_two_holes holes
  have len : ({0,1}:Finset Z).card=2 := by decide
  have room : 1<H.card := by omega
  have s0 := test.point_span hq cover room len 0 (by simp)
  have s1 := test.point_span hq cover room len 1 (by simp)
  have low := lower_moments hq de hH s0 s1
  have high := fourth_moment hq de hH s0 s1
  have all (n : ℕ) (hn : n≤3) : stop (signs M N) d e n=0 := by
    have cases' : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases cases' with rfl|rfl|rfl|rfl
    · exact low.1
    · exact low.2.1
    · exact low.2.2
    · exact high
  exact impossible_four_weights m holes dis all

theorem nine_simple {q : ℂ} (hq : IsPrimitiveRoot q 22) : simple q 9 := by
  intro p h
  have a := on_both_rank hq (nine_minor hq) p h
  omega

end Singleton

end Regular

end Grading

end Cyc22.Rect
