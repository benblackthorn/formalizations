module

public import ConductorDescent.SmallNorm.MarkedBlocks

/-!
# Assigning the completed letters to blocks

Inspect the marks in a fixed order. Keep every block selected so
far. If the next mark does not occur in those blocks, select a
new block through it. In this way a mark already covered never
uses a new free choice. Distinctness of the marks will allow the
whole list of marks to be removed at the end.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Finset

variable {s p d : ℕ} {X Y : Multiset ℕ}

/-- The choices are no new block, a triangle, a pentagon, or
a heptagon. The marked letter determines the offset. -/
@[expose]
def choice (d : ℕ) (i : Fin 4) : Multiset ℕ :=
  ![0, block 3 (Fin.ofNat (35 + 1) (d % 35)), block 5 (Fin.ofNat (21 + 1) (d % 21)),
    block 7 (Fin.ofNat (15 + 1) (d % 15))] i

private theorem offset_of_mem (hd : d < 105) (hs : 0 < s) {x : Fin (s + 1)}
    (hit : d ∈ block p x) : x = Fin.ofNat (s + 1) (d % s) := by
  rw [block, bag] at hit
  obtain ⟨j, _, eq⟩ := Multiset.mem_map.mp hit
  change free x j.val = d at eq
  rw [free] at eq
  split at eq
  · rename_i low
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := Nat.mod_lt d hs; omega : d % s < s + 1),
      ← eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
  omega

private theorem take_block (hd : d < 105) (split : Blocks X) (hit : d ∈ X) :
    ∃ i : Fin 4, i ≠ 0 ∧ ∃ Y, Blocks Y ∧ X = choice d i + Y := by
  induction split with
  | nil => simp at hit
  | tri x tail ih =>
    rcases Multiset.mem_add.mp hit with here | there
    · exact ⟨1, by decide, _, tail, by rw [offset_of_mem hd (by decide) here]; rfl⟩
    obtain ⟨i, ne, Y, good, eq⟩ := ih there
    exact ⟨i, ne, _, .tri x good, by rw [eq, add_left_comm]⟩
  | pent x tail ih =>
    rcases Multiset.mem_add.mp hit with here | there
    · exact ⟨2, by decide, _, tail, by rw [offset_of_mem hd (by decide) here]; rfl⟩
    obtain ⟨i, ne, Y, good, eq⟩ := ih there
    exact ⟨i, ne, _, .pent x good, by rw [eq, add_left_comm]⟩
  | sept x tail ih =>
    rcases Multiset.mem_add.mp hit with here | there
    · exact ⟨3, by decide, _, tail, by rw [offset_of_mem hd (by decide) here]; rfl⟩
    obtain ⟨i, ne, Y, good, eq⟩ := ih there
    exact ⟨i, ne, _, .sept x good, by rw [eq, add_left_comm]⟩

private theorem advance (hd : d < 105) (split : Blocks Y) (hit : d ∈ X + Y) :
    ∃ i : Fin 4, (i = 0 ↔ d ∈ X) ∧ ∃ Z, Blocks Z ∧ X + Y = X + choice d i + Z := by
  by_cases present : d ∈ X
  · exact ⟨0, iff_of_true rfl present, Y, split, by rw [show choice d 0 = 0 by rfl, add_zero]⟩
  obtain ⟨i, ne, Z, good, eq⟩ := take_block hd split
    ((Multiset.mem_add.mp hit).resolve_left present)
  exact ⟨i, iff_of_false ne present, Z, good, by rw [eq, add_assoc]⟩

/-- The chosen size u cannot exceed n. A positive remainder below
five must have size three. -/
@[expose]
def Remainder (n u : ℕ) : Prop := u ≤ n ∧ (n - u = 0 ∨ n - u = 3 ∨ 5 ≤ n - u)

theorem Blocks.size (h : Blocks Y) : Y.card = 0 ∨ Y.card = 3 ∨ 5 ≤ Y.card := by
  induction h with
  | nil => simp
  | tri _ _ ih | pent _ _ ih | sept _ _ ih =>
    rw [Multiset.card_add, block_card]
    omega

private theorem remainder {n : ℕ} (h : Blocks Y) (sum : (X + Y).card = n) :
    Remainder n X.card := by
  rw [Multiset.card_add] at sum
  unfold Remainder
  have := h.size
  omega

/-- The part fixed by the three marks. -/
@[expose]
def threePart (a b c : Fin 4) : Multiset ℕ :=
  choice 0 a + choice 15 b + choice 45 c

/-- The part fixed by four marks. -/
@[expose]
def fourPart (D : Fin 4 → ℕ) (a b c d : Fin 4) : Multiset ℕ :=
  choice (D 0) a + choice (D 1) b + choice (D 2) c + choice (D 3) d

/-- Selection conditions for the three marks. -/
@[expose]
def SelectThree (n : ℕ) (a b c : Fin 4) : Prop :=
  a ≠ 0 ∧ (b = 0 ↔ 15 ∈ choice 0 a) ∧ (c = 0 ↔ 45 ∈ choice 0 a + choice 15 b) ∧
    Remainder (n + 3) (threePart a b c).card

/-- Selection conditions for the four marks. -/
@[expose]
def SelectFour (n : ℕ) (D : Fin 4 → ℕ) (a b c d : Fin 4) : Prop :=
  a ≠ 0 ∧ (b = 0 ↔ D 1 ∈ choice (D 0) a) ∧
    (c = 0 ↔ D 2 ∈ choice (D 0) a + choice (D 1) b) ∧
    (d = 0 ↔ D 3 ∈ choice (D 0) a + choice (D 1) b + choice (D 2) c) ∧
    Remainder (n + 4) (fourPart D a b c d).card

private theorem all_marks {n : ℕ} (X : Multiset ℕ) (D : Fin n → ℕ) (i) :
    D i ∈ X + bag D := Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ (mem_univ_val i)))

theorem select_three (split : Blocks (X + bag heptad)) :
    ∃ a b c, SelectThree X.card a b c ∧ ∃ Y, Blocks Y ∧ X + bag heptad = threePart a b c + Y := by
  obtain ⟨a, ha, U, gu, e⟩ := take_block (d := 0) (by decide) split (all_marks X heptad 0)
  obtain ⟨b, hb, V, gv, f⟩ := advance (d := 15) (by decide) gu
    (show 15 ∈ choice 0 a + U by rw [← e]; exact all_marks X heptad 1)
  obtain ⟨c, hc, Y, gy, g⟩ := advance (d := 45) (by decide) gv
    (show 45 ∈ choice 0 a + choice 15 b + V by rw [← f, ← e]; exact all_marks X heptad 2)
  have eq : X + bag heptad = threePart a b c + Y := e.trans (f.trans g)
  exact ⟨a, b, c, ⟨ha, hb, hc, remainder gy (by rw [← eq, Multiset.card_add, bag_card])⟩,
    Y, gy, eq⟩

theorem select_four {D : Fin 4 → ℕ} (small : ∀ i, D i < 105) (split : Blocks (X + bag D)) :
    ∃ a b c d, SelectFour X.card D a b c d ∧
      ∃ Y, Blocks Y ∧ X + bag D = fourPart D a b c d + Y := by
  obtain ⟨a, ha, U, gu, e⟩ := take_block (small 0) split (all_marks X D 0)
  obtain ⟨b, hb, V, gv, f⟩ := advance (small 1) gu
    (show D 1 ∈ choice (D 0) a + U by rw [← e]; exact all_marks X D 1)
  obtain ⟨c, hc, W, gw, g⟩ := advance (small 2) gv
    (show D 2 ∈ choice (D 0) a + choice (D 1) b + V by rw [← f, ← e]; exact all_marks X D 2)
  obtain ⟨d, hd, Y, gy, j⟩ := advance (small 3) gw
    (show D 3 ∈ choice (D 0) a + choice (D 1) b + choice (D 2) c + W by
      rw [← g, ← f, ← e]
      exact all_marks X D 3)
  have eq : X + bag D = fourPart D a b c d + Y := e.trans (f.trans (g.trans j))
  exact ⟨a, b, c, d, ⟨ha, hb, hc, hd, remainder gy (by rw [← eq, Multiset.card_add, bag_card])⟩,
    Y, gy, eq⟩

end ConductorDescent.SmallNorm.Time
