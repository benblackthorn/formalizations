module

public import ConductorDescent.Applications.TripleStrict
public import ConductorDescent.Applications.TripleUpper

/-!
# Canonical placements in each role
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Canonical placements with a choice of middle part. -/
@[expose]
noncomputable def catalog : Finset Record := placements ×ˢ Finset.range 3

variable {i j : ℕ} {X : Record}

theorem mem_catalog : X ∈ catalog ↔ Reduced X.1.1 ∧ Admits X.1.1 X.1.2 ∧ X.2 < 3 := by
  rw [catalog, Finset.mem_product, mem_placements, Finset.mem_range, and_assoc]

theorem minimal (hi : i < rows) {a : ZMod 29} (ha : a ≠ 0) (e : Bool) :
    primary i ≤ key (item i) a e := by
  obtain ⟨hs, ht⟩ := optimal hi ha
  rcases (show e = label i ∨ e = (!label i) from
    (by decide : ∀ a b : Bool, a = b ∨ a = (!b)) _ _) with he | he
  · rw [he]
    exact hs
  rw [he]
  exact ht.le

private theorem compare (hi : i < rows) (hj : j < rows) (he : item i = item j) :
    primary i ≤ primary j := by
  obtain ⟨a, ha, h⟩ := primary_eq hj
  rw [h, ← he]
  exact minimal hi ha _

theorem item_inj (hi : i < rows) (hj : j < rows) (he : item i = item j) : i = j := by
  have hm := le_antisymm (compare hi hj he) (compare hj hi he.symm)
  have hc := complete_ext he hm
  rcases lt_trichotomy i j with h | h | h
  · exact ((complete_lt h hj).ne hc).elim
  · exact h
  exact ((complete_lt h hi).ne hc.symm).elim

theorem catalog_eq : (Finset.range rows).image item = catalog := by
  have h : Set.InjOn item ↑(Finset.range rows) := fun _ hi _ hj =>
    item_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hb := Finset.mem_range.mp hi
    rw [mem_catalog]
    exact ⟨item_reduced hb, item_admits hb, item_role i⟩
  rw [Finset.card_image_of_injOn h, Finset.card_range, catalog,
    Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_right 3 placements_bound

end ConductorDescent.Triples
