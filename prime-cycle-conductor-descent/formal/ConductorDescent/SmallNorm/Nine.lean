module

public import ConductorDescent.SmallNorm.Eight
import ConductorDescent.SmallNorm.NineInventory
import ConductorDescent.SmallNorm.NineSeventhFrames
import ConductorDescent.SmallNorm.NineTriangleFrames
import ConductorDescent.SmallNorm.NineTerminal
import ConductorDescent.SmallNorm.CompanionCodes
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.SplitFourteen
import Mathlib.GroupTheory.PGroup

/-!
# No vanishing row at order nine

A short completion leaves three seventh-root families and four
fifteenth-root families. The time equations eliminate all but
six normalized numberings of a single inventory. A single weighted lag
rules out each of these.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

namespace Time.Nine

variable {G : Type u} [CommGroup G] [Fintype G] {k d : ℕ} {A B : G → ℂ}
  {ξ : ℂ} {D : Fin d → ℕ}

private theorem heptad_case (size : Fintype.card G = 9) (ok : Compatible ξ heptad B)
    (split : Blocks (codes ξ (rowBag B) + bag heptad)) : False := by
  rcases heptad_inventory ((coded_length ξ B).trans size) split with ⟨x, eq⟩ | ⟨x, eq⟩
  · obtain ⟨_, sys, _⟩ := ok eq
    exact Seventh.fourFive_limit sys
  obtain ⟨_, sys, _⟩ := ok eq
  rcases Seventh.pairsThree_limit sys with h | h | h | h
  · exact pairsFive_excluded (by rwa [show x = 5 from Fin.ext h] at sys)
  · exact pairsTwenty_excluded (by rwa [show x = 20 from Fin.ext h] at sys)
  · exact pairsTwentyFive_excluded (by rwa [show x = 25 from Fin.ext h] at sys)
  exact pairsThirty_excluded (by rwa [show x = 30 from Fin.ext h] at sys)

private theorem rest_case (size : Fintype.card G = 9) (ok : Compatible ξ heptad B)
    (split : Blocks (codes ξ (rowBag B) + bag rest)) : False := by
  obtain ⟨x, y, eq⟩ := rest_inventory ((coded_length ξ B).trans size) split
  obtain ⟨_, sys, _⟩ := ok eq
  obtain ⟨hx, hy⟩ := Seventh.threeSix_limit sys
  rw [show x = 20 from Fin.ext hx, show y = 20 from Fin.ext hy] at sys
  exact doubleTwenty_excluded sys

private theorem fifteen_case (ho : Odd k) (size : Fintype.card G = 9)
    (pair : (A, B) ∈ legendrePairs k G) (left : (powerImage 105 (rowBag A)).card ≤ 3)
    (h : IsPrimitiveRoot ξ 105) (ok : Compatible ξ fifteen B)
    (split : Blocks (codes ξ (rowBag B) + bag fifteen)) : False := by
  rcases fifteen_inventory ((coded_length ξ B).trans size) split with
    eq | eq | ⟨x, eq⟩ | ⟨x, eq⟩
  · obtain ⟨_, sys, _⟩ := ok eq
    exact Fifteenth.rightSeven_excluded sys
  · obtain ⟨_, sys, _⟩ := ok eq
    exact Fifteenth.leftSeven_excluded sys
  · obtain ⟨t, sys, read⟩ := ok eq
    rcases Fifteenth.freeFive_limit sys with seven | full
    · rw [show x = 7 from Fin.ext seven] at sys
      exact fiveSeven_excluded sys
    rw [show x = 14 from Fin.ext full] at sys read
    exact terminal ho size pair left h (base_word read (by decide)) sys
  obtain ⟨_, sys, _⟩ := ok eq
  rcases Fifteenth.freeThree_limit sys with e | e | e | e | e
  · rw [show x = 0 from Fin.ext e] at sys
    exact threeZero_excluded sys
  · rw [show x = 7 from Fin.ext e] at sys
    exact threeSeven_excluded sys
  · rw [show x = 14 from Fin.ext e] at sys
    exact threeFourteen_excluded sys
  · rw [show x = 21 from Fin.ext e] at sys
    exact threeTwentyOne_excluded sys
  rw [show x = 28 from Fin.ext e] at sys
  exact threeTwentyEight_excluded sys

omit [CommGroup G] in
private theorem split (ho : Odd k) (three : 3 ∣ k) (size : Fintype.card G = 9)
    (row : IsRow k B) (h : IsPrimitiveRoot ξ 105) (legal : AllLetters k (marks ξ D))
    (eq : rowSum B + (marks ξ D).sum = 0) (small : ∀ i, D i < 105) (cubes : DistinctCubes D)
    (low : d ≤ 4) :
    Blocks (codes ξ (rowBag B) + bag D) ∧ (powerImage 105 (rowBag B)).card ≤ 5 := by
  apply coded_marks ho h _ small cubes (by omega)
  have len : (rowBag B + marks ξ D).card ≤ 13 := by
    rw [Multiset.card_add, card_rowBag, marks, card_rowBag, Fintype.card_fin]
    omega
  exact split_fourteen ho three
    (fun z hz => (Multiset.mem_add.mp hz).elim (letters_rowBag _ row z) (legal z))
    (by rw [Multiset.sum_add]; exact eq) (by omega) (by omega)

theorem exclude (ho : Odd k) (three : 3 ∣ k) (size : Fintype.card G = 9)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (left : (powerImage 105 (rowBag A)).card ≤ 3) : False := by
  obtain ⟨C, more, ξ, h, forms⟩ := canonical_marks ho pair zero
  rcases forms with ⟨sd, side⟩ | ⟨fd, eq⟩
  · have triple : AllLetters k (marks ξ heptad) :=
      marks_legal h sd (s := 15) rfl (by decide)
    rcases side with eq | eq
    · obtain ⟨blocks, few⟩ := split ho three size more.2.1 h triple eq (by decide)
        (by unfold DistinctCubes; decide) (by decide)
      exact heptad_case size
        (compatible ho three more zero h triple (by decide) (.inr eq) few) blocks
    have legal : AllLetters k (marks ξ rest) := marks_legal h sd (s := 15) rfl (by decide)
    obtain ⟨blocks, few⟩ := split ho three size more.2.1 h legal eq (by decide)
      (by unfold DistinctCubes; decide) (by decide)
    exact rest_case size
      (compatible ho three more zero h triple (by decide) (.inl (opposite_marks h eq)) few) blocks
  have legal : AllLetters k (marks ξ fifteen) := marks_legal h fd (s := 7) rfl (by decide)
  obtain ⟨blocks, few⟩ := split ho three size more.2.1 h legal eq (by decide)
    (by unfold DistinctCubes; decide) (by decide)
  exact fifteen_case ho size more left h
    (compatible ho three more zero h legal (by decide) (.inr eq) few) blocks

end Time.Nine

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

theorem exclude_nine (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 9)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (first : Three k 3 3 3 (rowBag A)) : False := by
  let := IsPGroup.commGroupOfCardEqPrimeSq (G := G) (p := 3)
    (by rw [Nat.card_eq_fintype_card, size]; decide)
  have pp : Nat.Prime 3 := by decide
  have dv : 3 ∣ 105 := by decide
  exact Time.Nine.exclude ho (least.symm ▸ Nat.minFac_dvd _) size pair zero
    (first.labels pp pp pp dv dv dv)

theorem nonzero_through_nine (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G ≤ 9)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  by_cases early : Fintype.card G ≤ 8
  · exact nonzero_through_eight ho least early pair zero
  rcases third_row ho least (by omega) pair zero with ⟨_, _⟩ | ⟨_, _⟩ | ⟨n, h⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · omega
  · omega
  · exact exclude_nine ho least n pair zero h
  all_goals omega

end ConductorDescent.SmallNorm
