module

import Cyc22EraseLiveLabels
public import Cyc22EraseLiveBridge
public import Cyc22EraseFixedAddress

public section

open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_half
open Cyc22.LengthInterface.Boundary renaming frequency_reverse → undo

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Fixed
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {X Y : Finset G}

/-- Representation allowing exchange of supports and simultaneous complementation. -/
@[expose] def Visit (X Y : Finset G) : Prop :=
  Address X Y ∨ Address Y X ∨ Address Xᶜ Yᶜ ∨ Address Yᶜ Xᶜ

theorem transpose (hq : IsPrimitiveRoot q 22) (src : Live q X Y) :
    Live q Y X ∧ (Radial q Y X ↔ Radial q X Y) := by
  obtain ⟨h,w,line⟩ := src.2.2.2
  have other := Dihedral.at_rows hq src.2.1 src.1 (Dihedral.paired line)
  exact ⟨other, fun ok => (Dihedral.swap_valid hq other ok).2,
    fun ok => (Dihedral.swap_valid hq src ok).2⟩

theorem crossed (hq : IsPrimitiveRoot q 22) (src : Live q X Y) :
    Live q Xᶜ (freqZeros Y) ∧ (Radial q Xᶜ (freqZeros Y) ↔ Radial q X Y) := by
  obtain ⟨h,w,line⟩ := src.2.2.2
  have other := Dihedral.at_rows hq (size_eleven src.1).1
    (reflected_half src.2.1) (Dihedral.paired (Dihedral.turn_lines hq line))
  refine ⟨other, ?_, ?_⟩
  · intro ok
    have out := Dihedral.turn_valid hq other ok
    rw [undo, compl_compl] at out
    exact (Dihedral.swap_valid hq out.1 out.2).2
  · intro ok
    have out := Dihedral.turn_valid hq src ok
    exact (Dihedral.swap_valid hq out.1 out.2).2

theorem both (hq : IsPrimitiveRoot q 22) (src : Live q X Y) :
    IsPrimitiveRoot (q ^ (-1 : G).val) 22 ∧
    Live (q ^ (-1 : G).val) Xᶜ Yᶜ ∧
    (Radial (q ^ (-1 : G).val) Xᶜ Yᶜ ↔ Radial q X Y) := by
  let a : Gate.Step := (1,0)
  let b : Gate.Step := (⟨-1,-1,by simp,by simp⟩,0)
  have factor : (a.1*b.1).val = (-1 : G) := by
    change (1 : G)*(-1) = -1
    rw [one_mul]
  have rows : LiveTwo.pullMask a Xᶜ = Xᶜ := by
    ext i
    have stay : Gate.act a i = i := by
      change (1 : G)*i + 0 = i
      rw [one_mul, add_zero]
    rw [LiveTwo.at_pull, stay]
  have cols : LiveTwo.pullMask b (freqZeros Y) = Yᶜ := by
    ext j
    have reflect : Gate.act b j = -j := by
      change (-1 : G)*j + 0 = -j
      rw [neg_one_mul, add_zero]
    rw [LiveTwo.at_pull, reflect]
    simp [freqZeros]
  obtain ⟨live, restore⟩ := crossed hq src
  have lifted := physical hq live a b
  rw [factor, rows, cols] at lifted
  exact ⟨lifted.1, lifted.2.1, lifted.2.2.trans restore⟩

theorem at_visit (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (visit : Visit X Y) : Radial q X Y := by
  rcases visit with direct | swapped | dual | reversed
  · exact radial_at hq src direct
  · obtain ⟨other, restore⟩ := transpose hq src
    exact restore.mp (radial_at hq other swapped)
  · obtain ⟨hr, other, restore⟩ := both hq src
    exact restore.mp (radial_at hr other dual)
  · obtain ⟨hr, other, restore⟩ := both hq src
    obtain ⟨turned, back⟩ := transpose hr other
    exact restore.mp (back.mp (radial_at hr turned reversed))

theorem test_visit (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (visit : Visit X Y) : LiveBridge.Test q X Y :=
  (LiveBridge.tested hq (LiveTwo.live n)).mpr (at_visit hq (LiveTwo.live n) visit)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Fixed
end
