module

public import ConductorDescent.SmallNorm.ThirdRows
import ConductorDescent.SmallNorm.CanonicalMarks
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.ExteriorBlocks
import ConductorDescent.SmallNorm.TenCompare
import ConductorDescent.SmallNorm.TenInventory

/-!
# Nonvanishing at order ten

The comparison uses the two cosets of a subgroup of order five.
A first matching of the companion's occurrences suffices for the
parity tests. Recover any exterior cycle, match the occurrences
again, and use the crossing and lag tests on the final matching.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

namespace Time.Ten

private theorem completed {d : ℕ} {ξ : ℂ} {D : Fin d → ℕ} {f : Bool}
    (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (form : Two k 3 7 (rowBag A) ∨ Two k 5 5 (rowBag A))
    (mark : Completion k B ξ D) (check : Checks D f)
    (small : d ≤ 4) (cubes : DistinctCubes D)
    (classify : ∀ {X : Multiset ℕ}, X.card = 10 →
      (Blocks (X + bag D) ∨ ∃ j, X + bag D = exceptionalCodes j) → Inventory f X) : False := by
  obtain ⟨split, few⟩ := completion_inventory ho (least.symm ▸ Nat.minFac_dvd _) mark.root
    (letters_rowBag _ pair.2.1) mark.legal mark.sum mark.small cubes (by rw [card_rowBag]; omega)
  obtain ⟨V, second, eq⟩ := classify (by rw [codes_card, card_rowBag, size]) split
  obtain ⟨t, read⟩ := codes_match mark.root eq
  obtain ⟨s, sides⟩ := partition size
  obtain ⟨r, matchup⟩ := align sides.halves t
  obtain ⟨right, restore⟩ := mark.recover ho least pair.2.1 few second.bounds.2 t read
  have left : (powerImage 105 (rowBag A)).card ≤ 2 := by
    rcases form with h | h <;> exact h.labels (by decide) (by decide) (by decide) (by decide)
  have data : Data k A B s := ⟨ho, pair, zero, sides, left, right⟩
  have ok := data.admitted mark check matchup second.bounds.1 read
  obtain ⟨z, hz, exact_word⟩ := restore (second.single ok)
  obtain ⟨U, first, fits⟩ := first_fits mark.root ho.pos form
  exact data.exclude mark check first fits second hz exact_word

theorem exclude (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (form : Two k 3 7 (rowBag A) ∨ Two k 5 5 (rowBag A)) : False := by
  obtain ⟨C, other, ξ, h, cases⟩ := canonical_marks ho pair zero
  rcases cases with ⟨sd, eq | eq⟩ | ⟨fd, eq⟩
  · have legal : AllLetters k (marks ξ heptad) := marks_legal h sd (s := 15) rfl (by decide)
    exact completed ho least size other zero form ⟨h, legal, eq, by decide⟩ heptad_check
      (by decide) (by unfold DistinctCubes; decide) heptad_inventory
  · have legal : AllLetters k (marks ξ rest) := marks_legal h sd (s := 15) rfl (by decide)
    exact completed ho least size other zero form ⟨h, legal, eq, by decide⟩ rest_check
      (by decide) (by unfold DistinctCubes; decide) rest_inventory
  have legal : AllLetters k (marks ξ fifteen) := marks_legal h fd (s := 7) rfl (by decide)
  exact completed ho least size other zero form ⟨h, legal, eq, by decide⟩ fifteen_check
    (by decide) (by unfold DistinctCubes; decide) fifteen_inventory

end Time.Ten

/-- A vanishing row is impossible on either group of order ten. -/
theorem three_at_10 (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  apply Time.Ten.exclude ho least size pair zero
  rcases third_row ho least (by omega) pair zero with
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, form⟩ | ⟨_, _⟩
  all_goals first | exact form | omega

end ConductorDescent.SmallNorm
