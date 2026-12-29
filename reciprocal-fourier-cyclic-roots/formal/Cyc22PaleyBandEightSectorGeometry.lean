module

public import Cyc22PaleyBandEightRectangle
public import Cyc22SquareFullCounts
import Cyc22SquareLossBudget
import Cyc22SquareSortedRank
import Cyc22SquareNullity
import Cyc22LiteralResidualTransposeRank

public section

/-! Same-q geometry of the original ordered width-eight positive carrier.
This role retains only the two geometry declarations of SectorJoin.
Neither the signed mass nor the isolated-contact reduction is used. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

namespace SectorJoin

variable {q : C22ProjectiveRoot} {T : Masks}

theorem bounds (h : T ∈ positiveSites q 8 8) :
    majority T.1 ≤ 7 ∧ 4 ≤ majority T.2 := by
  rcases T with ⟨U,V⟩
  obtain ⟨⟨hu,hv⟩,hf,hl⟩ := membership.mp h
  change U.card = 8 at hu
  change V.card = 8 at hv
  obtain ⟨_,huv,_⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  obtain ⟨ht,hm,_⟩ := split_numbers V
  rw [loss_sites] at hl
  dsimp only at hl ⊢
  omega

/-- This transposes only membership in the full positive square carrier. -/
theorem reverse_gate (h : T ∈ positiveSites q 8 8) :
    T.swap ∈ positiveSites q 8 8 := by
  rcases T with ⟨U,V⟩
  obtain ⟨⟨hu,hv⟩,hf,hl⟩ := membership.mp h
  change U.card = 8 at hu
  change V.card = 8 at hv
  change (V,U) ∈ positiveSites q 8 8
  refine membership.mpr ⟨⟨hv,hu⟩,?_,?_⟩
  · change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card at hf
    change majority V + doubles U ≤ U.card ∧ doubles V + majority U ≤ U.card
    omega
  · simp only [loss_sites] at hl ⊢
    rw [c22OrderedFourierMinor_rank_swap q U V]
    omega

end SectorJoin

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
