module

public import Cyc22PaleyEightNoSpareFourCarrier

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field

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

/-- Literal orientation of the disjoint 4+4 rows and 7+2 columns. -/
structure Frame (X Y C D : Keys) : Prop where
  x : X.card = 4
  y : Y.card = 4
  dis : Disjoint X Y
  c : C.card = 7
  d : D.card = 2

/-- Field sum of the elements in a row set. -/
abbrev tot := @Seven.Low.total
/-- Residues missing from both chosen row sets. -/
abbrev missing (X Y : Keys) := (X ∪ Y)ᶜ

theorem tot_full : tot Finset.univ = 0 := by
  simpa only [pow_one,tot,Seven.Low.total] using
    FiniteField.sum_pow_lt_card_sub_one F 1 (by rw [ZMod.card]; decide)

variable {X Y C D : Keys}

theorem Frame.cover (f : Frame X Y C D) : (X ∪ Y).card = 8 := by
  rw [Finset.card_union_of_disjoint f.dis,f.x,f.y]

theorem Frame.omitted (f : Frame X Y C D) : (missing X Y).card = 3 := by
  rw [missing,Finset.card_compl,ZMod.card,f.cover]

theorem Frame.freq (f : Frame X Y C D) : (Cᶜ).card = 4 := by
  rw [Finset.card_compl,ZMod.card,f.c]

theorem Frame.totals (f : Frame X Y C D) :
    tot X + tot Y + tot (missing X Y) = 0 := by
  rw [← tot_full]
  simp only [tot,Seven.Low.total,missing,← Finset.sum_union f.dis,
    Finset.sum_add_sum_compl]

theorem Frame.pull (f : Frame X Y C D) (k : Chart) :
    Frame (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) := by
  refine ⟨(pull_card _ _).trans f.x,(pull_card _ _).trans f.y,?_,
    (pull_card _ _).trans f.c,(pull_card _ _).trans f.d⟩
  exact Finset.disjoint_left.mpr fun {x} h j =>
    Finset.disjoint_left.mp f.dis ((pull_mem _ _ x).mp h) ((pull_mem _ _ x).mp j)

theorem row_total (k : Chart) (X : Keys) :
    tot (pullKeys k.row X) = (tot X-X.card*k.m)/k.a := by
  have backward (x : F) : k.row.symm x = (x-k.m)/k.a := rfl
  simp only [tot,Seven.Low.total,pullKeys,Finset.sum_image k.row.symm.injective.injOn,
      backward]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]

theorem col_total (k : Chart) (C : Keys) :
    tot (pullKeys k.col C) = k.a*(tot C-C.card*k.u) := by
  simp only [tot,Seven.Low.total,pullKeys,Finset.sum_image k.col.symm.injective.injOn,
      Chart.col_back]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
