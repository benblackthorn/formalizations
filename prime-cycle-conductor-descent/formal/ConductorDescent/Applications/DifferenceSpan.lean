module

public import ConductorDescent.Applications.DifferenceSets

/-!
# Reading the finite calculation

The common triple is present on both sides. The proof first reads
the test at the chosen upper row, then at the larger new element
of the lower row. At size five the last element is the smaller one.
-/

public section

namespace ConductorDescent.DifferenceTests

/-- The third coordinates of the five normalized triples. -/
@[expose]
def Normal (z : ZMod 29) : Prop := z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 9

variable {z x y u v : ZMod 29} {S T : Finset (ZMod 29)}

private theorem checked_at (h : Normal z) : tripleTest z.val = true := by
  apply checked
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem not_used (h : x ∉ ({0, 1, z} : Finset (ZMod 29))) :
    used z.val x.val = false := by
  have he : x.val ≠ (0 : ZMod 29).val ∧ x.val ≠ (1 : ZMod 29).val ∧ x.val ≠ z.val := by
    simpa only [(ZMod.val_injective 29).ne_iff, Finset.mem_insert, Finset.mem_singleton,
      not_or] using h
  change x.val ≠ 0 ∧ x.val ≠ 1 ∧ x.val ≠ z.val at he
  simp [used, he.1, he.2.1, he.2.2]

private theorem lower (hz : Normal z) (hx : x ∉ ({0, 1, z} : Finset (ZMod 29)))
    (hy : y ∉ ({0, 1, z} : Finset (ZMod 29))) (ho : x.val < y.val)
    (hu : u ∉ ({0, 1, z} : Finset (ZMod 29)))
    (hl : (differenceSet (firstRow z x y) {0, 1, z}).card ≤ 10) :
    lastTwo z.val x.val y.val u.val = true := by
  have h := checked_at hz
  unfold tripleTest at h
  have h₁ := below_at h y.val_lt
  rw [not_used hy, Bool.false_or] at h₁
  have h₂ := below_at h₁ ho
  rw [not_used hx, Bool.false_or, lowerRow, (corners_exact z x y).small hl,
    Bool.not_true, Bool.false_or] at h₂
  have h₃ := below_at h₂ u.val_lt
  rwa [not_used hu, Bool.false_or] at h₃

private theorem mono (b : ZMod 29) (S T : Finset (ZMod 29)) :
    (differenceSet S T).card ≤ (differenceSet S (insert b T)).card := by
  apply Finset.card_le_card
  intro d hd
  obtain ⟨t, ht, s, hs, rfl⟩ := mem_differenceSet.mp hd
  exact mem_differenceSet.mpr ⟨t, Finset.mem_insert_of_mem ht, s, hs, rfl⟩

theorem four (hz : Normal z) (hx : x ∉ ({0, 1, z} : Finset (ZMod 29)))
    (hy : y ∉ ({0, 1, z} : Finset (ZMod 29))) (ho : x.val < y.val)
    (hu : u ∉ ({0, 1, z} : Finset (ZMod 29)))
    (hl : (differenceSet (firstRow z x y) (insert u {0, 1, z})).card ≤ 9) :
    InArc (differenceSet (firstRow z x y) (insert u {0, 1, z})) := by
  have he := lower hz hx hy ho hu ((mono u _ _).trans (hl.trans (by decide)))
  have hr := (corners_exact z x y).extend u
  apply hr.arc
  simp only [lastTwo, Bool.and_eq_true] at he
  have h₁ := he.1
  rwa [hr.small hl, Bool.not_true, Bool.false_or] at h₁

theorem five (hz : Normal z) (hx : x ∉ ({0, 1, z} : Finset (ZMod 29)))
    (hy : y ∉ ({0, 1, z} : Finset (ZMod 29))) (ho : x.val < y.val)
    (hu : u ∉ ({0, 1, z} : Finset (ZMod 29))) (hv : v ∉ ({0, 1, z} : Finset (ZMod 29)))
    (hv' : v.val < u.val)
    (hl : (differenceSet (firstRow z x y) (insert v (insert u {0, 1, z}))).card ≤ 10) :
    InArc (differenceSet (firstRow z x y) (insert v (insert u {0, 1, z}))) := by
  have hl' := (mono v _ _).trans hl
  have he := lower hz hx hy ho hu ((mono u _ _).trans hl')
  have hr := (corners_exact z x y).extend u
  apply (hr.extend v).arc
  simp only [lastTwo, Bool.and_eq_true] at he
  have h₁ := he.2
  rw [hr.small hl', Bool.not_true, Bool.false_or] at h₁
  have h₂ := below_at h₁ hv'
  rwa [not_used hv, Bool.false_or, (hr.extend v).small hl,
    Bool.not_true, Bool.false_or] at h₂

end ConductorDescent.DifferenceTests
