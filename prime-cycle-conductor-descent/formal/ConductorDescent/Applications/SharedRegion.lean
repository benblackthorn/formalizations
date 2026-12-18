module

public import ConductorDescent.Applications.SharedWindows
public import ConductorDescent.Applications.UnequalTen

/-!
# Oriented intervals for two five-site masks

Write k for the size of the intersection. The available
complement has 14+2k sites. Use j for the number of common
sites in the lower half when the anchor is fixed. The value
six requests the ordinary, unrestricted list of subsets.
-/

public section

namespace ConductorDescent.SharedSigns

open Triples

open Unequal (Test item)
open Progression (Coeffs)

/-- Use the restoration rule appropriate to this orientation. -/
@[expose]
def trial (a w j k : ℕ) (c : List SignSearch.Block) :=
  if j = 6 then standard a w (14 + 2 * k) k c else oriented a w (7 + k) j k c

/-- A range with checked weights and both required width bounds. -/
@[expose]
def Checked (a w j k : ℕ) : Prop :=
  w ≤ OddCatalog.width ∧ w * Solo.weightCard (7 + k) j ≤ OddCatalog.width ∧
    ∃ c, trial a w j k c = true

/-- An interval covered by checked ranges. -/
@[expose]
def Region (a w j k : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + w → ∃ b d p, i = b + p ∧ p < d ∧ Checked b d j k

variable {a w p j k r v' : ℕ} {A P Q G : Part} {u v : Coeffs}

theorem Checked.region (h : Checked a w j k) : Region a w j k := by
  intro i hi ht
  exact ⟨a, w, i - a, by omega, by omega, h⟩

theorem Region.join (h : Region a w j k) (g : Region (a + w) v' j k) :
    Region a (w + v') j k := by
  intro i hi ht
  by_cases he : i < a + w
  · exact h i hi he
  exact g i (by omega) (by omega)

theorem Checked.excludes (hc : Checked a w j k) (hp : p < w)
    (he : item (a + p) = (A, P, Q)) (hn : (A ∪ P ∪ Q)ᶜ.card = 14 + 2 * k)
    (hs : G ⊆ (A ∪ P ∪ Q)ᶜ) (hg : G.card = k)
    (hj : j = 6 ∨ Unequal.fixed.testBit (a + p) = true ∧ (Folded.lower G).card = j)
    (h : Test A (P ∪ G) (Q ∪ G) u v r) : False := by
  obtain ⟨hw, hw', c, ht⟩ := hc
  rw [trial] at ht
  split at ht
  · exact standard_excludes hp hw he hn hs hg h ht
  rename_i hu
  obtain ⟨hf, hl⟩ := hj.resolve_left hu
  exact oriented_excludes hp hw hw' he hf (hn.trans (by omega)) hs hg hl h ht

/-- Positions of ordered supports with the prescribed sizes. -/
@[expose]
def chosen (k : ℕ) :=
  Unequal.addresses (5 - k) (5 - k) &&& (DigitCheck.mask 124000 ^^^ Unequal.inverted)

/-- Split the ordered list by the symmetry of the anchor. -/
@[expose]
def positions (j k : ℕ) :=
  chosen k &&& (if j = 6 then DigitCheck.mask 124000 ^^^ Unequal.fixed else Unequal.fixed)

/-- Every support position is in a checked range. -/
@[expose]
def Complete (j k : ℕ) : Prop :=
  positions j k = 0 ∨ ∃ a w, positions j k = DigitCheck.mask w <<< a ∧ Region a w j k

end ConductorDescent.SharedSigns
