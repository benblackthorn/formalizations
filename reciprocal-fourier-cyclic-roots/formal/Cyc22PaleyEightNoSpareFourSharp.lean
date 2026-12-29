module

import Cyc22PaleyEightNoSpareDisjoint
public import Cyc22PaleyEightNoSpareFourQuartet

public section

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

open FiveCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

/-- A spare minus zero would give a second two-key layer with
one original mark and a new mark. Both are forced to be antipodes;
this is impossible while retaining the first mark. -/
theorem Normal.no_spare (f : Normal X Y C D) (w : ChannelsAt q X Y C D A B)
    {x : F} (hx : ft q (A-B) x = 0) : x ∈ D := by
  obtain ⟨t,ht,u⟩ := quartet f.toFrame.freq
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp f.d
  have hi : i ∈ D := by rw [e]; simp
  have hj : j ∈ D := by rw [e]; simp
  have a := f.at_mark ⟨A,B,w⟩ ht u hi
  have b := f.at_mark ⟨A,B,w⟩ ht u hj
  have t₀ := (signs a b ne).2.1
  by_contra v
  have d : i ≠ x := fun p => v (p ▸ hi)
  have f' : Normal X Y C {i,x} :=
    ⟨⟨f.x,f.y,f.dis,f.c,Finset.card_eq_two.mpr ⟨i,x,d,rfl⟩⟩,f.m0,f.w0,f.x01⟩
  have w' : ChannelsAt q X Y C {i,x} A B := by
    refine ⟨w.left,w.right,w.plus,?_,w.nontrivial⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with yb | h
    · rw [yb]; exact w.minus i hi
    rwa [Finset.mem_singleton.mp h]
  have c := f'.at_mark ⟨A,B,w'⟩ ht u (show x ∈ ({i,x} : Keys) by simp)
  have t₁ := (signs a c d).2.1
  exact v ((t₀.trans t₁.symm) ▸ hj)

theorem Normal.sharp (f : Normal X Y C D) (w : ChannelsAt q X Y C D A B) :
    (∀ x, ft q (A+B) x = 0 ↔ x ∈ C) ∧ (∀ x, ft q (A-B) x = 0 ↔ x ∈ D) := by
  obtain ⟨a,_,_,z⟩ := plus_row w f.dis
  refine ⟨fun x => ⟨?_,w.plus x⟩,fun x => ⟨fun h => f.no_spare w h,w.minus x⟩⟩
  intro h
  exact Classical.byContradiction fun k => top_live f.toFrame.cover f.c a w.plus z k h

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
