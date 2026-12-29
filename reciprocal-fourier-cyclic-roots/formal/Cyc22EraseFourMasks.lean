module

public import Cyc22EraseFourArms

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Decision procedure for membership in the two retained quadruples. -/
local instance keptDecision (r s t u : Key) : Decidable (Kept r s t u) := by
  unfold Kept
  infer_instance

/-- Decision procedure for the specified ticket patterns. -/
local instance specificDecision (p : Ticket) : Decidable (Specific p) := by
  unfold Specific Pattern
  infer_instance

/-- Discard 0 and 1 only because the actual board excludes both.
At the remaining keys the strict chain tests all four-subsets once. -/
private theorem mask0 : TestM 0 := by decide +kernel
private theorem mask1 : TestM 1 := by decide +kernel
private theorem mask2 : TestM 2 := by decide +kernel
private theorem mask3 : TestM 3 := by decide +kernel
private theorem mask4 : TestM 4 := by decide +kernel
private theorem mask5 : TestM 5 := by decide +kernel
private theorem mask6 : TestM 6 := by decide +kernel
private theorem mask7 : TestM 7 := by decide +kernel
private theorem mask8 : TestM 8 := by decide +kernel
private theorem mask9 : TestM 9 := by decide +kernel
private theorem mask10 : TestM 10 := by decide +kernel

theorem all_masks (x : Key) : TestM x := by
  have cover : ∀ a : Key, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by decide
  rcases cover x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mask0
  · exact mask1
  · exact mask2
  · exact mask3
  · exact mask4
  · exact mask5
  · exact mask6
  · exact mask7
  · exact mask8
  · exact mask9
  · exact mask10

variable {q : ℂ}

theorem exact_board (hq : IsPrimitiveRoot q 22) {w : MapKey} {M : Finset Key}
    {p : LayerPair} {c a b d v j l : Key} (board : Board q w M p c a b d v j l) :
    ∃ s : Bool, shape M = row s := by
  obtain ⟨r,s,t,u,selection,lo,rs,st,tu⟩ := increasing board.labels
  have f := forced hq board selection
  rcases all_masks r lo s rs t st u tu f.mass with keep | ⟨nz,check⟩
  · exact literal selection keep
  obtain ⟨e,m,n⟩ := f.step nz
  rcases oriented check m n with bad | bad
  · exact (no_collision board.cols board.rows e bad).elim
  · have flip : Slots p.swap.swap c a b d := board.cols
    exact (no_collision (p:=p.swap) board.rows flip e.symm bad).elim

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
