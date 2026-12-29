module

public import Cyc22PaleyEightNoSpareFourCount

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

namespace ThreeCut

open FiveCut FourCut

/-- Ordered four-by-four row layers and the two actual signed column
layers, with the smaller layer contained in the larger. -/
structure Panels (X Y C D : Keys) : Prop where
  x : X.card = 4
  y : Y.card = 4
  dis : Disjoint X Y
  c : C.card = 6
  d : D.card = 3
  sub : D ⊆ C

variable {X Y C D : Keys}

theorem Panels.omitted (f : Panels X Y C D) : (missing X Y).card = 3 := by
  rw [missing,Finset.card_compl,ZMod.card,Finset.card_union_of_disjoint f.dis,f.x,f.y]

theorem Panels.extra (f : Panels X Y C D) : (C \ D).card = 3 := by
  rw [Finset.card_sdiff_of_subset f.sub,f.c,f.d]

theorem Panels.pull (f : Panels X Y C D) (k : Chart) :
    Panels (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) := by
  refine ⟨(pull_card _ _).trans f.x,(pull_card _ _).trans f.y,?_,
    (pull_card _ _).trans f.c,(pull_card _ _).trans f.d,?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro z a b
    exact Finset.disjoint_left.mp f.dis ((pull_mem k.row X z).mp a)
      ((pull_mem k.row Y z).mp b)
  intro z hz
  exact (pull_mem k.col C z).mpr (f.sub ((pull_mem k.col D z).mp hz))

theorem Panels.totals (f : Panels X Y C D) :
    tot X + tot Y + tot (missing X Y) = 0 := by
  rw [← tot_full]
  simp only [tot,Seven.Low.total,missing,← Finset.sum_union f.dis,Finset.sum_add_sum_compl]

/-- The new row of the determinant is last. A single ordering of the
three shared frequencies is used for all four determinants. -/
abbrev minor (q : C22ProjectiveRoot) (x : Row F) (m : CentralFold.TripleJets.Labels) (v : F) :=
  (patch q (border m v) x).det

theorem minor_blade (q : C22ProjectiveRoot) (x : Row F)
    (m : CentralFold.TripleJets.Labels) (v : F) :
    minor q x m v =
      blade (waveRow q x (m 0)) (waveRow q x (m 1))
        (waveRow q x (m 2)) (waveRow q x v) :=
  patch_blade _ _ _ _ _ _

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
