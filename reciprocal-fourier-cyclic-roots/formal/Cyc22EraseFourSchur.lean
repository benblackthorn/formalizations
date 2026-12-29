module

public import Cyc22EraseFourCorner

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

variable {q : ℂ}

/-- The determinant is the only spectral datum on this finite layout.
Both anchors are exclusive; the common key occupies the final row and column. -/
structure Board (q : ℂ) (w : MapKey) (M : Finset Key)
    (p : LayerPair) (c a b d v j l : Key) : Prop where
  labels : FourKeys M
  cols : Slots p c a b d
  rows : Slots p.swap c v j l
  determinant : Corrected (edge q w M v a) j l b d c (11 * Sound.wave q w (fld c))

theorem swap_common {p : LayerPair} {c a b d c' v j l : Key}
    (e : Slots p c a b d) (f : Slots p.swap c' v j l) : c' = c := by
  have m : c' ∈ p.2 := f.common
  have n : c' ∈ p.1 := by
    change c' ∈ p.swap.2
    rw [f.short]
    simp
  rw [e.short] at m
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  rcases m with t | t | t | t
  · exact t
  · exact False.elim (e.na (t ▸ n))
  · exact False.elim (e.nb (t ▸ n))
  · exact False.elim (e.nd (t ▸ n))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
