module

public import ConductorDescent.Applications.PooledPacking
public import ConductorDescent.Applications.PlaneAllocation

/-!
# Six-slot words in exponents modulo twenty-five

The nonzero classes of the union are represented in the positive
half by the nearer of a residue and its negative. The two rows
keep separate multiplicities.
-/

public section

namespace ConductorDescent.Pooled

/-- An ordered list of six slot labels. -/
abbrev Word := Fin 6 → Fin 25

export Plane (row)

/-- The ordinary residues in the list. -/
@[expose]
def digits (u : Word) : Finset ℕ := Finset.univ.image fun j => (u j).val

/-- Number of slots with residue i. -/
@[expose]
def number (u : Word) (i : ℕ) : ℕ := (Finset.univ.filter fun j => (u j).val = i).card

/-- The inventory for a pair of words. -/
@[expose]
def quantity (u v : Word) : ℕ → ℕ → ℕ := fun r => number (row u v r)

/-- The positive representative up to sign. -/
@[expose]
def ab (i : ℕ) : ℕ := min i (25 - i)

/-- Positive representatives of nonzero occupied classes. -/
@[expose]
def classes (u v : Word) : Finset ℕ := ((digits u ∪ digits v).image ab).erase 0

/-- Listing the positive representatives once each. -/
structure Listing (u v : Word) (x : List ℕ) : Prop extends Positive x where
  classes_eq : classes u v = x.toFinset

variable {u v : Word} {x : List ℕ} {r i : ℕ}

theorem number_pos : 0 < number u i ↔ i ∈ digits u := by
  simp only [number, Finset.card_pos, Finset.Nonempty, digits, Finset.mem_filter,
    Finset.mem_image]

theorem number_val (u : Word) (i : Fin 25) :
    number u i.val = (Finset.univ.filter fun j => u j = i).card := by
  simp [number, Fin.ext_iff]

theorem digits_lt (hi : i ∈ digits u) : i < 25 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact (u j).isLt

theorem ab_bound (hi : i < 25) (hn : i ≠ 0) : 0 < ab i ∧ ab i ≤ 12 := by
  unfold ab
  omega

theorem union_lt (hi : i ∈ digits u ∪ digits v) : i < 25 :=
  (Finset.mem_union.mp hi).elim digits_lt digits_lt

theorem class_bound (hi : i ∈ classes u v) : 0 < i ∧ i ≤ 12 := by
  obtain ⟨h, he⟩ := Finset.mem_erase.mp hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  exact ab_bound (union_lt hj) (fun hz => h (by rw [hz]; rfl))

theorem class_mem (hi : i ∈ digits u ∪ digits v) (hn : i ≠ 0) : ab i ∈ classes u v :=
  Finset.mem_erase.mpr ⟨(ab_bound (union_lt hi) hn).1.ne',
    Finset.mem_image_of_mem _ hi⟩

theorem Listing.covers (h : Listing u v x) (hi : i ∈ digits (row u v r)) :
    i ∈ signed x := by
  by_cases hn : i = 0
  · exact signed_iff.mpr (Or.inl hn)
  have hu : i ∈ digits u ∪ digits v := by
    unfold row at hi
    split at hi
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ hi
  have he := class_mem hu hn
  rw [h.classes_eq, List.mem_toFinset] at he
  have hb := digits_lt hi
  by_cases hl : i ≤ 12
  · exact signed_iff.mpr (Or.inr (Or.inl (by rwa [show ab i = i by unfold ab; omega] at he)))
  exact signed_iff.mpr (Or.inr (Or.inr ⟨_, he, by unfold ab; omega⟩))

end ConductorDescent.Pooled
