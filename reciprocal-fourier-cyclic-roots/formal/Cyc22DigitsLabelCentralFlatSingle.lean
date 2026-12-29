module

public import Cyc22DigitsLabelCentralFlatPulse
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- A ten-plus-one row mask is independent against any order
eleven column transversal using both parities. The minority site
may repeat a majority key or occupy the missing key. -/
theorem single_physical (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 11) (hv : V.card = 11)
    (hb : bandMinority U = 1) (he : 0 < bandMinority V) (hr : doubles V = 0) :
    U.card ≤ (c22OrderedFourierMinor q U V).rank := by
  have h₁ := key_total U
  have h₂ := key_majority U
  have h₃ := (split_numbers U).1
  have h₄ := key_majority V
  have h₅ := (split_numbers V).1
  have hc : (keys V 0).card < 11 := by omega
  have hd : (keys V 1).card < 11 := by omega
  have ha : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((key_inter V).trans hr))
  have hg : keys V 0 ∪ keys V 1 = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hk := key_sizes V
    rw [Finset.card_univ,ZMod.card]
    omega
  by_contra hn
  obtain ⟨A,B,w⟩ := physical_channels (lt_of_not_ge hn)
  rcases le_total (keys U 1).card (keys U 0).card with h|h
  · exact one_pulse (X := keys U 0) (Y := keys U 1) (by omega) (by omega) hc hd ha hg w
  · exact one_pulse (X := keys U 1) (Y := keys U 0) (by omega) (by omega) hc hd ha hg w.swap

/-- Exclude b=0 by the rank edge, then b=1 by the missing-site
probe. This is a necessary gate only, not a support count. -/
theorem strict_gate {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 11) (hv : V.card = 11)
    (hf : Fits (U,V)) (ho : bandMinority U < bandMinority V)
    (hl : 0 < loss q (sites (U,V))) :
    2 ≤ bandMinority U ∧ bandMinority U ≤ 4 ∧
      bandMinority V ≤ 5 ∧ doubles V < bandMinority U ∧ doubles U ≤ bandMinority U := by
  have hp := (positive_bounds (hu.trans hv.symm).le hf hl).2.1
  obtain ⟨ha,hb,hj⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  rw [loss_sites] at hl
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  have hn : bandMinority U ≠ 1 := by
    intro h
    have hr := single_physical q hu hv h (by omega) (by omega)
    omega
  omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
