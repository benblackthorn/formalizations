module

import Cyc22PaleyEightNoSpareSixSplit
import Cyc22SixPowerOrient
public import Cyc22PaleyEightNoSpareThreeFactor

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

namespace Repeated

open FiveCut FourCut

/-- The six-site band contains the full two-site band. The shared
column key is retained, not deleted from either sign. -/
structure Layers (q : C22ProjectiveRoot) (X Y C D : Keys) : Prop where
  x : X.card = 6
  y : Y.card = 2
  small : Y ⊆ X
  c : C.card = 5
  d : D.card = 4
  overlap : (C ∩ D).card = 1
  live : Holds q X Y C D

variable {q : C22ProjectiveRoot} {U V : Shore}
  {X Y C D : Keys} {A B : Signal}

theorem orient (w : ChannelsAt q X Y C D A B) (hx : X.card = 6)
    (hy : Y.card = 2) (u : (X ∩ Y).card = 2)
    (m : max C.card D.card = 5) (e : C.card+D.card = 9)
    (v : (C ∩ D).card = 1) :
    ∃ C D, Layers q X Y C D := by
  have a : X ∩ Y = Y :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [u,hy])
  have s : Y ⊆ X := fun v h => (Finset.mem_inter.mp (show v ∈ X ∩ Y by rw [a]; exact h)).1
  by_cases b : C.card = 5
  · exact ⟨C,D,hx,hy,s,b,by omega,v,A,B,w⟩
  exact ⟨D,C,hx,hy,s,by omega,by omega,by rw [Finset.inter_comm,v],A,-B,switch_sign w⟩

theorem actual (p : (U,V) ∈ positiveSites q 8 9)
    (m : majority U = 6) (u : doubles U = 2) (v : doubles V = 1) :
    ∃ X Y C D, Layers q X Y C D := by
  obtain ⟨a,b⟩ := sizes p
  obtain ⟨A,B,w⟩ := witness p
  have i := (key_total U).trans a
  have j := (key_majority U).trans m
  have s := (key_inter U).trans u
  have l := (key_majority V).trans (six_split p m).1
  have h := (key_total V).trans b
  have g := (key_inter V).trans v
  by_cases c : (keys U 0).card = 6
  · exact ⟨_,_,orient w c (by omega) s l h g⟩
  exact ⟨_,_,orient w.swap (by omega) (by omega) (by rw [Finset.inter_comm,s]) l h g⟩

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
