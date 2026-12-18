module

public import ConductorDescent.SmallNorm.FourPowers
import ConductorDescent.Interval.SevenDistinct
import ConductorDescent.Interval.TriangleSliceCount
import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Slices
import Mathlib.Tactic.LinearCombination

/-!
# When a shortest slice has length two

If the shortest slice is missing from another slice then the latter
has at least four terms. At total weight sixteen equality is forced.
A two-term sum with a four-term representation has modulus one, so
its two letters have the same cube. The four replacements occupy all
other cube classes.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Interval.Triangles Finset

variable {X Z : Multiset ℂ}

private theorem one_cube (left : AllLetters 15 X) (right : AllLetters 15 Z)
    (same : X.sum = Z.sum) (two : X.card = 2) (four : Z.card = 4) :
    ∃ a, powerImage 3 X = {a} := by
  have unit := double_four (by decide : Odd 15) left right same two four
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp two
  have hx := left x (by simp)
  have hy := left y (by simp)
  have nx := letter_ne_zero (by decide : 15 ≠ 0) hx
  have ny := letter_ne_zero (by decide : 15 ≠ 0) hy
  simp [star_add,
    star_eq_inv (by decide : 15 ≠ 0) hx, star_eq_inv (by decide : 15 ≠ 0) hy] at unit
  field_simp at unit
  have cube : x ^ 3 = y ^ 3 := by linear_combination (x - y) * unit
  exact ⟨y ^ 3, by simp [powerImage, cube]⟩

theorem common_pair (Y : Fin 7 → Multiset ℂ) (letters : ∀ i, AllLetters 15 (Y i))
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (parts : X = ∑ i, (Y i).map (fun z => (root (7 * 15) ^ 15) ^ i.val * z))
    (small : X.card ≤ 16) (repeated : X.card = 16 → ¬ X.Nodup)
    {u : Fin 7} (two : (Y u).card = 2) (least : ∀ j, 2 ≤ (Y j).card) :
    ∀ i, Y u ≤ Y i := by
  have sub (i) (h : (Y i).card < 4) : Y u ≤ Y i := by
    apply contain_if_small (by decide : 0 < 15) (least_three (by decide : Odd 15) (by decide))
      (by decide) _ _ (letters u) (letters i) (by omega) (same u i)
    intro q next
    obtain ⟨j, hj⟩ := (by decide : Odd 15).of_dvd_nat next.dvd
    have := next.lt
    rw [two, show 3 - 2 = 1 by decide, one_mul]
    omega
  intro i
  by_contra miss
  have big : 4 ≤ (Y i).card := by by_contra! h; exact miss (sub i h)
  let f := fun j => (Y j).card
  have mass : (∑ j, f j) = X.card := (weight_of_slices _ _ parts).symm
  rw [← sum_erase_add _ _ (mem_univ i)] at mass
  have low : ∑ _j ∈ univ.erase i, 2 ≤ ∑ j ∈ univ.erase i, f j :=
    sum_le_sum fun j _ => least j
  have count : ∑ _j ∈ univ.erase i, 2 = 12 := by simp [card_erase_of_mem (mem_univ i)]
  change 4 ≤ f i at big
  have four : f i = 4 := by omega
  obtain ⟨a, single⟩ := one_cube (letters u) (letters i) (same u i) two four
  have outside := four_outside single
    (cube_labels_needed (letters u) (letters i) (by omega) (same u i) miss)
  have distinct := distinct_at_four (letters u) (letters i) (same u i) two four single outside
  apply repeated (by omega)
  rw [parts]
  apply separate (by decide : Nat.Prime 7) (by decide : 0 < 15) (by decide) Y letters
  intro j
  by_cases ji : j = i
  · exact ji ▸ distinct.2
  have equal : ∑ _j ∈ univ.erase i, 2 = ∑ j ∈ univ.erase i, f j := by omega
  have all : 2 = f j := (sum_eq_sum_iff_of_le (fun l _ => least l)).mp equal j
    (mem_erase.mpr ⟨ji, mem_univ j⟩)
  change 2 = (Y j).card at all
  rw [← Multiset.eq_of_le_of_card_le (sub j (by omega)) (by omega)]
  exact distinct.1

end ConductorDescent.SmallNorm
