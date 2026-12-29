module

public import Cyc22EraseFourScreen

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Decision procedure for the separation condition on the jet indices. -/
local instance awayDecision (x y a : F) : Decidable (Away x y a) := by
  unfold Away
  infer_instance

/-- Decision procedure for the bad collision condition. -/
local instance badDecision (h i : Points F) : Decidable (Bad h i) := by
  unfold Bad Collision
  infer_instance

/-- Sorted first exclusive label on the row arm. Each leaf quantifies
all unused second-arm labels, not a list of putative survivors. -/
private theorem arm0 : TestH 0 := by decide +kernel
private theorem arm1 : TestH 1 := by decide +kernel
private theorem arm2 : TestH 2 := by decide +kernel
private theorem arm3 : TestH 3 := by decide +kernel
private theorem arm4 : TestH 4 := by decide +kernel
private theorem arm5 : TestH 5 := by decide +kernel
private theorem arm6 : TestH 6 := by decide +kernel
private theorem arm7 : TestH 7 := by decide +kernel
private theorem arm8 : TestH 8 := by decide +kernel
private theorem arm9 : TestH 9 := by decide +kernel
private theorem arm10 : TestH 10 := by decide +kernel

theorem all_arms (x : F) : TestH x := by
  have cover : ∀ a : F, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by decide
  rcases cover x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact arm0
  · exact arm1
  · exact arm2
  · exact arm3
  · exact arm4
  · exact arm5
  · exact arm6
  · exact arm7
  · exact arm8
  · exact arm9
  · exact arm10

theorem no_collision {p : LayerPair} {c a b d v j l : Key}
    (i : Slots p c a b d) (h : Slots p.swap c v j l)
    (s : (labels v j l c).sum = (labels a b d c).sum) :
    ¬ Bad (labels v j l c) (labels a b d c) := by
  intro bad
  obtain ⟨_,_,_,_,_,e⟩ := normalized i h s bad
  obtain ⟨x,_,_,_,_,xy,ab,bd,r⟩ := increasing_failure e
  exact fails_at (all_arms x) xy ab bd r

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
