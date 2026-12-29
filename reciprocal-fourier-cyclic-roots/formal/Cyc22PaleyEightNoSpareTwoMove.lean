module

public import Cyc22PaleyEightNoSpareTwoInput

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

namespace TwoCut

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

theorem pull_shared (k : Chart) (C D : Keys) :
    pullKeys k.col C ∩ pullKeys k.col D = pullKeys k.col (C ∩ D) := by
  ext x
  simp only [pull_mem,Finset.mem_inter]

theorem Active.move (f : Active q X Y C D A B) (k : Chart) :
    Active q (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) (k.pull q A) (k.pull q B) := by
  refine ⟨(pull_card _ _).trans f.x,(pull_card _ _).trans f.y,?_,
    (pull_card _ _).trans f.c,(pull_card _ _).trans f.d,?_,
    k.channel_iff.mpr f.w,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun {z} a b =>
      Finset.disjoint_left.mp f.dis ((pull_mem _ _ z).mp a) ((pull_mem _ _ z).mp b)
  · rw [pull_shared,pull_card,f.common]
  · intro t
    rw [← k.pull_sum,k.pull_ft,pull_mem,mul_eq_zero,or_iff_right (capWave_ne _ _)]
    exact f.sharp.1 _
  intro t
  rw [← k.pull_diff,k.pull_ft,pull_mem,mul_eq_zero,or_iff_right (capWave_ne _ _)]
  exact f.sharp.2 _

theorem Active.omitted (f : Active q X Y C D A B) : (missing X Y).card = 3 := by
  rw [missing,Finset.card_compl,ZMod.card,Finset.card_union_of_disjoint f.dis,f.x,f.y]

theorem Active.omitted_pivot (f : Active q X Y C D A B) (y : F) :
    ∃ w ∈ missing X Y, w ≠ y := by
  obtain ⟨l,i,e⟩ := pack_three f.omitted
  rw [← e]
  by_cases a : l 0 = y
  · exact ⟨l 1,in_sites l 1,fun b => i.1 (a.trans b.symm)⟩
  exact ⟨l 0,in_sites l 0,a⟩

/-- In centered coordinates the common pair has a fixed order −h,h.
No sign choice on the ordered physical masks has been discarded. -/
structure Fixed (q : C22ProjectiveRoot) (X Y C D : Keys) (A B : Signal) (h : F) : Prop
    extends Active q X Y C D A B where
  x0 : tot X = 0
  miss : (1:F) ∈ missing X Y
  unit : h ≠ 0
  pair : C ∩ D = {-h,h}

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
