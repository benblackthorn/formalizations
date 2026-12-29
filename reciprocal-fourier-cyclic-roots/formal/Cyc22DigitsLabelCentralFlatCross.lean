module

public import Cyc22DigitsLabelCentralFlatWidth
public import Cyc22LiteralResidualTransposeRank
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- The unrestricted rectangular statement uses row nullity
rather than the signed residual. Even unbalanced cores can be
transported at the same q. -/
theorem loss_cross (q : C22ProjectiveRoot) (p : Masks) :
    loss q (sites (cross p)) = loss q (sites p) := by
  have hu := shore_size p.1
  have hv := shore_size p.2
  have ho : loss q (sites (other p)) + (p.1.card : ℤ) =
      loss q (sites p) + (p.2.card : ℤ) := by
    have hr := c22Actual_centralRank_add_order_eq_compl_add_card q (sites p)
    rw [← sites_other] at hr
    have h₁ := sites_card p
    have h₂ := sites_card (other p)
    change _ = ((p.2ᶜ)ᶜ).card + (p.1ᶜ).card at h₂
    rw [compl_compl] at h₂
    unfold loss
    omega
  rw [loss_sites q (other p)] at ho
  change ((p.1ᶜ).card : ℤ) -
    ((c22OrderedFourierMinor q p.1ᶜ p.2ᶜ).rank : ℤ) + p.1.card = _ at ho
  rw [loss_sites q (cross p)]
  change ((p.2ᶜ).card : ℤ) - ((c22OrderedFourierMinor q p.2ᶜ p.1ᶜ).rank : ℤ) = _
  rw [c22OrderedFourierMinor_rank_swap q p.1ᶜ p.2ᶜ]
  omega

theorem below_cross {B p : Masks} (h : Below B p) : Below (cross B) (cross p) :=
  ⟨Finset.compl_subset_compl.mpr h.2,Finset.compl_subset_compl.mpr h.1⟩

/-- Fourier and residual-column masks of the smallest dependent
support when the ambient loss is one. -/
@[expose] def focusMask (q : C22ProjectiveRoot) (p : Masks) : Masks :=
  c22LabelResidualMaskEquiv (core q (sites p))

theorem sites_focus (q : C22ProjectiveRoot) (p : Masks) :
    sites (focusMask q p) = core q (sites p) := sites_mask _

private theorem focus_le {q : C22ProjectiveRoot} {p : Masks}
    (h : loss q (sites p) = 1) :
    Below (focusMask q (cross p)) (cross (focusMask q p)) := by
  have hb : Below (focusMask q p) p :=
    sites_subset.mp (by rw [sites_focus]; exact core_subset _ _)
  have hl : 0 < loss q (sites (cross (focusMask q p))) := by
    rw [loss_cross,sites_focus,core_one h]; decide
  apply sites_subset.mp
  rw [sites_focus]
  exact core_le_positive (sites_subset.mpr (below_cross hb)) hl

theorem focus_cross {q : C22ProjectiveRoot} {p : Masks}
    (h : loss q (sites p) = 1) :
    focusMask q (cross p) = cross (focusMask q p) := by
  refine below_antisymm (focus_le h) ?_
  have hz := below_cross (focus_le ((loss_cross q p).trans h))
  rw [cross_involutive p,cross_involutive (focusMask q (cross p))] at hz
  exact hz

theorem bin_cross {q : C22ProjectiveRoot} {p : Masks}
    (h : loss q (sites p) = 1) :
    lineBin q (cross p) = (lineBin q p).swap := by
  let B := focusMask q p
  have hu := shore_size B.1
  have hv := shore_size B.2
  change (11 - (focusMask q (cross p)).1.card,(focusMask q (cross p)).2.card - 11) =
    (B.2.card - 11,11 - B.1.card)
  rw [focus_cross h]
  change (11 - (B.2ᶜ).card,(B.1ᶜ).card - 11) = _
  exact Prod.ext (show 11 - (B.2ᶜ).card = B.2.card - 11 by omega)
    (show (B.1ᶜ).card - 11 = 11 - B.1.card by omega)

theorem square_cross {p : Masks}
    (h : p ∈ squareMasks 11) : cross p ∈ squareMasks 11 := by
  obtain ⟨hs,hf⟩ := mem_squareMasks.mp h
  exact mem_squareMasks.mpr ⟨cross_shape hs,(cross_fits p).mpr hf⟩

theorem live_cross {q : C22ProjectiveRoot} {p : Masks}
    (h : Live q p) : Live q (cross p) := by
  refine ⟨square_cross h.1,(loss_cross q p).trans h.2.1,?_⟩
  rw [bin_cross h.2.1,h.2.2]; rfl

theorem joint_cross {q : C22ProjectiveRoot} {p : Masks}
    (h : Joint q p) : Joint q (cross p) :=
  ⟨live_cross h.1,live_cross h.2⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
