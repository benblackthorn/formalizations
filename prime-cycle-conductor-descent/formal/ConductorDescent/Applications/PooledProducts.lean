module

public import ConductorDescent.Applications.PooledRows
public import ConductorDescent.Applications.MarkedProducts

/-!
# Distinct block products as labelled edges

Tag each ordered pair of digits by its row. Different tags prevent
one product on each row from being confused with one product in total.
-/

public section

namespace ConductorDescent.Pooled

open Packed renaming Triple → Edge

/-- The ordinary digits and their row number. -/
@[expose]
def tag (r : ℕ) (p : Fin 25 × Fin 25) : Edge := (r, p.1.val, p.2.val)

/-- The full set of products for a directed difference. -/
@[expose]
def merged (u v : Word) (d : Fin 25) : Finset Edge :=
  (digitProducts u d).image (tag 0) ∪ (digitProducts v d).image (tag 1)

variable {u v : Word} {d i j k : Fin 25} {r s : ℕ} {p q : Fin 25 × Fin 25}

theorem tag_eq : tag r p = tag s q ↔ r = s ∧ p = q := by
  simp [tag, Prod.ext_iff, Fin.ext_iff]

theorem tag_inj (r : ℕ) : Function.Injective (tag r) := fun _ _ h => (tag_eq.mp h).2

theorem merged_card (u v : Word) (d : Fin 25) :
    (merged u v d).card = (digitProducts u d).card + (digitProducts v d).card := by
  have hd : Disjoint ((digitProducts u d).image (tag 0)) ((digitProducts v d).image (tag 1)) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hf
    exact (by decide : 1 ≠ (0 : ℕ)) (tag_eq.mp he).1
  rw [merged, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (tag_inj 0),
    Finset.card_image_of_injective _ (tag_inj 1)]

theorem tag_mem (hr : r < 2) :
    tag r p ∈ merged u v d ↔ p ∈ digitProducts (row u v r) d := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
    simp [merged, row, Finset.mem_image, tag_eq]

theorem tagged {e : Edge} (h : e ∈ merged u v d) :
    ∃ r < 2, ∃ p, p ∈ digitProducts (row u v r) d ∧ tag r p = e := by
  rcases Finset.mem_union.mp h with h | h
  · exact ⟨0, by decide, Finset.mem_image.mp h⟩
  exact ⟨1, by decide, Finset.mem_image.mp h⟩

theorem edge_form (hr : r < 2) (h : merged u v d = {tag r (i, j), tag r (j, k)}) :
    digitProducts (row u v r) d = {(i, j), (j, k)} ∧
    digitProducts (row u v (1 - r)) d = ∅ := by
  constructor
  · ext p
    rw [← tag_mem hr, h]
    simp [tag_eq]
  ext p
  rw [← tag_mem (by omega : 1 - r < 2), h]
  simp [tag_eq, show 1 - r ≠ r by omega]

theorem product_mem : (i, j) ∈ digitProducts u d ↔
    i.val ∈ digits u ∧ j.val ∈ digits u ∧ (j.val + d.val) % 25 = i.val := by
  have hm (l : Fin 25) : l ∈ Finset.univ.image u ↔ l.val ∈ digits u := by
    simp [digits, Finset.mem_image, Fin.ext_iff]
  rw [digitProducts, Finset.mem_filter, Finset.mem_product, hm, hm,
    sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add]
  simp only [and_assoc, eq_comm]

variable {a b : ℕ}

theorem merged_iff :
    (r, a, b) ∈ merged u v d ↔ r < 2 ∧ a ∈ digits (row u v r) ∧
      b ∈ digits (row u v r) ∧ (b + d.val) % 25 = a := by
  constructor
  · intro he
    obtain ⟨s, hs, p, hm, hg⟩ := tagged (u := u) (v := v) (d := d) he
    have hq := (product_mem (u := row u v s) (d := d) (i := p.1) (j := p.2)).mp hm
    have ht : s = r := congrArg Prod.fst hg
    have hi : p.1.val = a := congrArg (fun e : Edge => e.2.1) hg
    have hj : p.2.val = b := congrArg (fun e : Edge => e.2.2) hg
    rw [← ht, ← hi, ← hj]
    exact ⟨hs, hq⟩
  rintro ⟨hr, ha, hb, he⟩
  let i : Fin 25 := ⟨a, digits_lt ha⟩
  let j : Fin 25 := ⟨b, digits_lt hb⟩
  change tag r (i, j) ∈ merged u v d
  rw [tag_mem hr, product_mem]
  exact ⟨ha, hb, he⟩

end ConductorDescent.Pooled
