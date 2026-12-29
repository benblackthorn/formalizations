module

public import Cyclic22TaggedShoreExchange
public import Cyc22L198MaskCensus
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Sum

public section

namespace RF.CyclicRootRoles.At22.Literal

open Cyc22.LengthInterface (roster)

/-- Original coordinate and Fourier copies of the twenty-two site labels. -/
abbrev OriginalMark := @Legendre.Kary.Signed.Cyclic22Shore.FourierTag22

/-- The two original shores use the same normal representative map. -/
@[expose] def originalMark : OriginalMark ≃ Mark :=
  Equiv.sumCongr (ZMod.finEquiv 22).toEquiv (ZMod.finEquiv 22).toEquiv

/-- Split the original 44 labels without exchanging or reflecting either shore. -/
@[expose] def originalMask : Finset OriginalMark ≃ Mask :=
  (Equiv.finsetCongr originalMark).trans
    { toFun := fun R => (R.toLeft, R.toRight)
      invFun := fun p => p.1.disjSum p.2
      left_inv := fun R => Finset.toLeft_disjSum_toRight (u := R)
      right_inv := fun _ =>
        Prod.ext Finset.toLeft_disjSum Finset.toRight_disjSum }

theorem original_selected (R : Finset OriginalMark) (m : OriginalMark) :
    selected (originalMask R) (originalMark m) ↔ m ∈ R := by
  cases m with
  | inl i =>
    change (ZMod.finEquiv 22 i) ∈ (R.map originalMark.toEmbedding).toLeft ↔ _
    refine Finset.mem_toLeft.trans ?_
    simpa only [Equiv.symm_apply_apply] using!
      (Finset.mem_map_equiv (s := R) (f := originalMark) (b := originalMark (.inl i)))
  | inr j =>
    change (ZMod.finEquiv 22 j) ∈ (R.map originalMark.toEmbedding).toRight ↔ _
    refine Finset.mem_toRight.trans ?_
    simpa only [Equiv.symm_apply_apply] using!
      (Finset.mem_map_equiv (s := R) (f := originalMark) (b := originalMark (.inr j)))

/-- Bookkeeping only. `readback` must be proved on the original arrangement;
    a cardinality agreement cannot supply it. -/
@[expose] def originalRosterEquiv (flatLabels : Finset (Finset OriginalMark))
    (readback : ∀ R, R ∈ flatLabels ↔ originalMask R ∈ labels) :
    ↥flatLabels ≃ ↥(roster zeta) :=
  (originalMask.subtypeEquiv readback).trans addresses.symm

end RF.CyclicRootRoles.At22.Literal
