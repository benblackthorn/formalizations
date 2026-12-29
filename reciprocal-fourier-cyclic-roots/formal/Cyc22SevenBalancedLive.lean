module

public import Cyc22SevenPool
import Cyc22PaleyEightNoSpareRemove
import Cyc22PaleyEightNoSpareFourSigns

/-!
# A putative balanced-row parent would have a forbidden seven-column child
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Keep all seven sites of the larger parity, removing exactly one physical
site of the smaller parity from a ten-site column mask. -/
private theorem retain_seven (W : Shore) (hw : W.card = 10) (hm : majority W = 7) :
    ∃ Z : Shore, Z ⊆ W ∧ Z.card = 9 ∧ majority Z = 7 := by
  obtain ⟨s, t, hst, hs⟩ := Lift.ordered W
  have ht := (Lift.band_read W s t hst).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (keys W t).card by omega)
  let d := c22ActualSiteAtCRT t x
  have hd : d ∈ W := mem_keys.mp hx
  have h9 : (W.erase d).card = 9 := by
    rw [Finset.card_erase_of_mem hd, hw]
  refine ⟨W.erase d, Finset.erase_subset _ _, h9, ?_⟩
  have hk : keys (W.erase d) s = keys W s := by
    ext r
    have hne : c22ActualSiteAtCRT s r ≠ d := by
      intro bad
      apply hst
      have he := congrArg c22ActualSiteParity bad
      unfold d at he
      rwa [c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_parity] at he
    rw [mem_keys, mem_keys, Finset.mem_erase]
    exact and_iff_right hne
  obtain ⟨h₁,h₂,_,_⟩ := Lift.band_read (W.erase d) s t hst
  rw [hk] at h₁ h₂
  rw [max_eq_left (show (keys (W.erase d) t).card ≤ (keys W s).card by omega)] at h₂
  exact h₂.symm.trans (hs.trans hm)

/-- Neither balanced-row slice requires a second independent nondeletion
hypothesis: remove a smaller-layer column of a proposed parent. The resulting
child need not be the initial child, but it has the same row mask and root. -/
theorem four_live (p : (U,V) ∈ positiveSites q 8 9) (m : majority U = 4) :
    (U,V) ∉ EightField.deleted := by
  intro hd
  obtain ⟨c,hc⟩ := (Lift.deleted_iff_lift p).mp hd
  obtain ⟨_,ha⟩ := Lift.necessary p hc
  have h7 : majority (insert c V) = 7 := by
    rcases ha with h | h | h
    · have := h.1; omega
    · have := h.1; omega
    · exact h.2.2.1
  have hw : (U,insert c V) ∈ positiveSites q 8 10 := (Finset.mem_filter.mp hc).2.2
  have h10 : (insert c V).card = 10 := by
    rw [positiveSites, Finset.mem_filter] at hw
    exact (mem_shape.mp hw.1).2
  obtain ⟨Z,hz,h9,hz7⟩ := retain_seven _ h10 h7
  have hchild := EightField.NoSpare.remove_column hw hz h9
  exact EightField.NoSpare.FourCut.live_slice hchild m hz7
    ((EightField.deleted_iff q).mpr ⟨h9, insert c V, hz, hw⟩)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
