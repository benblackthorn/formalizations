module

public import Cyc22PaleyBandSevenRemainder
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

variable {q : C22ProjectiveRoot} {T : Masks}

/-- These conditions are necessary, not a definition of the loss-two locus. -/
@[expose] def Narrow (S R : Shore) : Prop :=
  majority S = 4 ∧ majority R = 6 ∧ doubles S = 0 ∧ doubles R ≤ 2

theorem budget (h : T ∈ positiveSites q 8 8) :
    majority T.1 ≠ majority T.2 ∧
    (loss q (sites T) = 1 ∨
      (loss q (sites T) = 2 ∧ (c22OrderedFourierMinor q T.1 T.2).rank = 6 ∧
        (Narrow T.1 T.2 ∨ Narrow T.2 T.1))) := by
  rcases T with ⟨U,V⟩
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp h
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 8 at hu
  change V.card = 8 at hv
  obtain ⟨ha,hb,hc⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  obtain ⟨ha₁,ha₂,ha₃⟩ := split_numbers U
  obtain ⟨hb₁,hb₂,hb₃⟩ := split_numbers V
  rw [loss_sites] at hl ⊢
  dsimp only at hl ⊢
  unfold Narrow
  omega

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
