module

import Cyc22SixPowerOrient
public import Cyc22PaleyEightNoSpareThreeOrientation
public import Cyc22SevenBalancedLive

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_columns → switch_sign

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

namespace TwoCut

open FiveCut FourCut

/-- Signed physical data. The exceptional minus key is *not* a
shared zero. Its nonvanishing comes from the actual no-parent law. -/
structure Active (q : C22ProjectiveRoot) (X Y C D : Keys) (A B : Signal) : Prop where
  x : X.card = 4
  y : Y.card = 4
  dis : Disjoint X Y
  c : C.card = 6
  d : D.card = 3
  common : (C ∩ D).card = 2
  w : ChannelsAt q X Y C D A B
  sharp : SharpPair q C D A B

variable {q : C22ProjectiveRoot} {U V : Shore} {X Y C D : Keys} {A B : Signal}

theorem actual (p : (U,V) ∈ positiveSites q 8 9) (r : majority U = 4)
    (u : doubles U = 0) (s : majority V = 6) (v : doubles V = 2) :
    ∃ C D A B, Active q (keys U 0) (keys U 1) C D A B := by
  obtain ⟨hu,hv⟩ := sizes p
  have e : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans u))
  have m := key_total U
  have n := key_majority U
  have i := key_total V
  have j := key_majority V
  have k := (key_inter V).trans v
  obtain ⟨A,B,g⟩ := witness p
  have d := (exact_signs p).mp (SevenOne.four_live p r) A B g
  by_cases t : (keys V 0).card = 6
  · exact ⟨keys V 0,keys V 1,A,B,by omega,by omega,e,t,by omega,k,g,d⟩
  refine ⟨keys V 1,keys V 0,A,-B,by omega,by omega,e,by omega,by omega,?_,
    switch_sign g,?_,?_⟩
  · rw [Finset.inter_comm,k]
  · simpa only [← sub_eq_add_neg] using d.2
  simpa only [sub_neg_eq_add] using d.1

theorem Active.shared (f : Active q X Y C D A B) {v : F} (h : v ∈ C ∩ D) :
    ft q A v = 0 ∧ ft q B v = 0 := by
  have i := shared_zero f.w h
  have j := f.w.plus v (Finset.mem_inter.mp h).1
  rw [ft_add,Pi.add_apply,i,add_zero] at j
  exact ⟨j,i⟩

theorem Active.exceptional (f : Active q X Y C D A B) {t : F} (h : t ∈ D \ C) :
    ft q A t ≠ 0 ∧ ft q B t = ft q A t := by
  obtain ⟨u,v⟩ := Finset.mem_sdiff.mp h
  have a := f.w.minus t u
  rw [ft_sub,Pi.sub_apply] at a
  have b := (sub_eq_zero.mp a).symm
  refine ⟨?_,b⟩
  intro z
  apply v
  apply (f.sharp.1 t).mp
  rw [ft_add,Pi.add_apply,b,z,add_zero]

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
