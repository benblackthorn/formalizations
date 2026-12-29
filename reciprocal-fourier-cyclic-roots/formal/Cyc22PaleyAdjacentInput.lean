module

public import Cyc22PaleySevenProjection
public import Cyc22PaleyEightFieldRank
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace AdjFold

variable {q : C22ProjectiveRoot}

/-- Split at the actual row majority, then at the number of column doubles.
No assumption about parity in a tie enters this partition. -/
@[expose] def majorSix (q : C22ProjectiveRoot) :=
  (positiveSites q 9 10).filter fun p => majority p.1 = 6

/-- Positive nine-by-ten sites whose first majority size differs from six. -/
@[expose] def other (q : C22ProjectiveRoot) :=
  (positiveSites q 9 10).filter fun p => ¬ majority p.1 = 6

/-- Sites with first majority six and a repeated residue on the second side. -/
@[expose] def repeated (q : C22ProjectiveRoot) :=
  (majorSix q).filter fun p => ¬ doubles p.2 = 0

/-- These are still hypotheses, not computed counts. The residual filters
include every point left over, even a point outside the predicted profiles. -/
structure Input (q : C22ProjectiveRoot) : Prop where
  seven : ((positiveSites q 7 8).filter fun p => ¬ majority p.1 = 6).card = 3 * 12100
  eight : (positiveSites q 8 9 \ EightField.deleted).card = 12100 + 2 * 24200
  twelve : ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600
  reverse : ((other q).filter fun p => ¬ 6 < majority p.1).card = 36300 + 48400
  plane : ((majorSix q).filter fun p => doubles p.2 = 0).card = 94380
  one : ((repeated q).filter fun p => doubles p.2 = 1).card = 12100
  rest : ((repeated q).filter fun p => ¬ doubles p.2 = 1).card = 24200

theorem seven (h : Input q) : (positiveSites q 7 8).card = 79860 := by
  have hp := Finset.card_filter_add_card_filter_not
    (s := positiveSites q 7 8) (fun p => majority p.1 = 6)
  rw [SevenField.majority_six_count,h.seven] at hp
  exact hp.symm

theorem eight (h : Input q) : (positiveSites q 8 9).card = 229900 := by
  have hp := Finset.card_sdiff_add_card_eq_card (EightField.deleted_sub q)
  rw [h.eight,EightField.deleted_count] at hp
  exact hp.symm

theorem nine (h : Input q) : (positiveSites q 9 10).card = 450120 := by
  have hr := Finset.card_filter_add_card_filter_not
    (s := repeated q) (fun p => doubles p.2 = 1)
  rw [h.one,h.rest] at hr
  have hd := Finset.card_filter_add_card_filter_not
    (s := majorSix q) (fun p => doubles p.2 = 0)
  unfold repeated at hr
  rw [h.plane,← hr] at hd
  have ho := Finset.card_filter_add_card_filter_not
    (s := other q) (fun p => 6 < majority p.1)
  rw [h.twelve,h.reverse] at ho
  have hp := Finset.card_filter_add_card_filter_not
    (s := positiveSites q 9 10) (fun p => majority p.1 = 6)
  unfold majorSix at hd
  unfold other at ho
  rw [← hd,← ho] at hp
  exact hp.symm

end AdjFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
