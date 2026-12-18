module

public import ConductorDescent.Applications.CoverWeights
public import ConductorDescent.Applications.CoverSymmetry

/-!
# Reading the five contributions

The five distinct upper sites specify the table. A bit on
the lower row supplies the unique possible partner of one
upper site at the requested difference.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {M : ℕ} {T : Finset (ZMod 29)} {z x y : ZMod 29}

private theorem read (h : Mask M T) (i d : ZMod 29) :
    hit M i.val d.val = if i - d ∈ T then 1 else 0 := by
  simp only [hit, ← diff_value, h _]

theorem read_entries (h : Mask M T) (hs : (firstRow z x y).card = 5) (d : ZMod 29) :
    entries z.val x.val y.val M d.val = differenceCount (firstRow z x y) T d := by
  let W : Finset (ZMod 29) := {z, x, y}
  have he : firstRow z x y = insert 0 (insert 1 W) := by
    ext
    simp only [firstRow, W, mem_insert, mem_union, mem_singleton]
    tauto
  have h₀ : (insert 1 W).card ≤ W.card + 1 := card_insert_le _ _
  have h₁ : W.card ≤ ({x, y} : Finset (ZMod 29)).card + 1 := card_insert_le _ _
  have h₂ : ({x, y} : Finset (ZMod 29)).card ≤ 2 := by
    simpa only [card_singleton, Nat.reduceAdd] using card_insert_le x ({y} : Finset (ZMod 29))
  rw [he] at hs
  have h₃ : 0 ∉ insert 1 W := by
    intro hh
    rw [insert_eq_of_mem hh] at hs
    omega
  rw [card_insert_of_notMem h₃] at hs
  have h₄ : 1 ∉ W := by
    intro hh
    rw [insert_eq_of_mem hh] at hs
    omega
  rw [card_insert_of_notMem h₄] at hs
  have h₅ : z ∉ ({x, y} : Finset (ZMod 29)) := by
    intro hh
    unfold W at hs
    rw [insert_eq_of_mem hh] at hs
    omega
  have h₆ : x ∉ ({y} : Finset (ZMod 29)) := by
    intro hh
    rw [insert_eq_of_mem hh, card_singleton] at h₁
    omega
  rw [entries, column_count, he, card_filter, sum_insert h₃, sum_insert h₄]
  rw [show hit M 0 d.val = hit M (0 : ZMod 29).val d.val from rfl,
    show hit M 1 d.val = hit M (1 : ZMod 29).val d.val from rfl]
  rw [read h, read h, read h, read h, read h]
  unfold W
  rw [sum_insert h₅, sum_insert h₆, sum_singleton]
  omega

end ConductorDescent.ThinProducts
