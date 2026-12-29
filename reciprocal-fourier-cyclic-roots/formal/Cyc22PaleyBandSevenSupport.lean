module

public import Cyc22DigitsLabelCentralFlatCross
public import Cyc22SquareLossBudget
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T p : Masks} {m n : ℕ}

/-- Ordered tags of the unique minimal nonzero dependency, with the
unselected coordinate sites on the second shore. -/
@[expose] def base :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.focusMask

theorem base_sites (q : C22ProjectiveRoot) (T : Masks) :
    sites (base q T) = core q (sites T) := sites_mask _

theorem base_below (q : C22ProjectiveRoot) (T : Masks) :
    Below (base q T) T := by
  apply sites_subset.mp
  rw [base_sites]
  exact core_subset q _

theorem unit_loss (hT : T ∈ positiveSites q 7 7) : loss q (sites T) = 1 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hT
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  have hb := loss_budget (q := q) (U := T.1) (V := T.2) (by omega) hf hl
  change (T.2.card : ℤ) + 4 * loss q (sites T) ≤ 2 * T.1.card at hb
  omega

theorem positive_base (hT : T ∈ positiveSites q 7 7) :
    Fits (base q T) ∧ loss q (sites (base q T)) = 1 := by
  refine ⟨fits_below (base_below q T) (Finset.mem_filter.mp hT).2.1,?_⟩
  rw [base_sites]
  exact core_one (unit_loss hT)

/-- For every intermediate mask both the same dependency and the fitting
inequalities survive. This is a Boolean interval, not a list of neighbours. -/
theorem interval (hT : T ∈ positiveSites q 7 7) (hp : Below p T)
    (hs : p ∈ shape m n) :
    p ∈ positiveSites q m n ↔ Below (base q T) p := by
  constructor
  · intro h
    apply sites_subset.mp
    rw [base_sites]
    exact core_le_positive (sites_subset.mpr hp) (Finset.mem_filter.mp h).2.2
  · intro hb
    have h := loss_mono q (sites_subset.mpr hb)
    rw [(positive_base hT).2] at h
    exact Finset.mem_filter.mpr
      ⟨hs,fits_below hp (Finset.mem_filter.mp hT).2.1,by omega⟩

/-- In particular any chosen subset of the same additional Fourier zeros
can be restored as coordinate columns; none has to be retested for Fits. -/
theorem columns {W : Shore} (hT : T ∈ positiveSites q 7 7) (hw : T.2 ⊆ W) :
    (T.1,W) ∈ positiveSites q 7 W.card ↔ W ⊆ (base q T).2 := by
  have hu := (mem_shape.mp (Finset.mem_filter.mp hT).1).1
  have hp : Below (T.1,W) T := ⟨Finset.Subset.refl _,hw⟩
  rw [interval hT hp (mem_shape.mpr ⟨hu,rfl⟩)]
  exact ⟨fun h => h.2,fun h => ⟨(base_below q T).1,h⟩⟩

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
