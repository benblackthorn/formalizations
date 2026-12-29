module

public import Cyc22EraseSplitRankTen

public section

/- A receipt uses original time and frequency ZERO masks, in that
   order. The auxiliary roster instead stores I and −(Jᶜ). -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical

variable {q : ℂ}

open Cyc22.LengthInterface.Boundary renaming frequency_reverse → undo

theorem member (q : ℂ) (I V : Finset G) :
    (I,V) ∈ roster q ↔ Live q I V := by
  unfold roster
  simp

attribute [local irreducible] roster

/- No rank premise. The nonzero test belongs to the very same
   two Lines and pinned solve, not a second lift of the masks. -/

/- On the same mark, the SIGNED Euler sum uses rows J and columns
   Iᶜ, not the block used by the border solve. -/

/- Completeness is against ALL original Live addresses. It does
   not discard a Live address whose radial test is not yet known. -/

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
