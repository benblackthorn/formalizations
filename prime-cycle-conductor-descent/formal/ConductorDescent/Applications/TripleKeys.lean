module

public import ConductorDescent.Applications.TripleData

/-!
# The two components of a ternary lag

One component counts transitions out of the middle part and
the other counts transitions between the two extreme parts.
The opposite orientation of a comparison negates these
components and exchanges them.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Middle against its complement, or one extreme against the other. -/
@[expose]
def measure (X : Record) (first : Bool) (t : ZMod 29) : ZMod 5 :=
  if first then edge (pick X 0) (pick X 0)ᶜ t else edge (pick X 1) (pick X 2) t

/-- Negation and exchange act simultaneously. -/
@[expose]
def oriented (X : Record) (rev first : Bool) (t : ZMod 29) : ZMod 5 :=
  if rev then -measure X (!first) t else measure X first t

/-- The threshold bits at ten successive multiples of d. -/
@[expose]
def test (X : Record) (d : ZMod 29) (rev : Bool) (n : ℕ) : Bool :=
  decide (n % 4 < (oriented X rev (decide (4 ≤ n % 8)) (d * ↑(10 - n / 8 : ℕ))).val)

/-- The key used to compare records. -/
@[expose]
def key (X : Record) (d : ZMod 29) (rev : Bool) : ℕ := rank (test X d rev) 80

variable {i d s : ℕ}

private theorem read_col (hi : i < rows) (r : ℕ) :
    read (col r) i = part (read left i) (read right i) r := by
  ext x
  rw [mem_read, col, part]
  split
  · exact mem_read.symm
  split
  · exact mem_read.symm
  rw [flip_bit (row_width hi), Nat.testBit_or, Finset.mem_compl, Finset.mem_union,
    mem_read, mem_read, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true]

theorem read_pick (hi : i < rows) (n : ℕ) :
    read (picked n) i = pick (item i) n := by
  change _ = part (read left i) (read right i) ((role i + n) % 3)
  rw [← read_col hi]
  ext x
  rw [mem_read, picked, small_eq, choose_bit (row_width hi), choose_bit (row_width hi),
    role, mem_read]
  cases (field 59).testBit i <;> cases (field 58).testBit i <;> simp

theorem component_bit (hi : i < rows) (hd : d < 29) (hs : s < 5) (first : Bool) :
    (component first d s).testBit i = true ↔ (measure (item i) first d).val = s := by
  have he : read (fun j => flip (picked 0 j)) i = (pick (item i) 0)ᶜ := by
    rw [← read_pick hi]
    ext x
    rw [mem_read, flip_bit (row_width hi), Finset.mem_compl, mem_read,
      Bool.not_eq_true', Bool.eq_false_iff]
  rw [component, measure]
  split
  · rw [overlap_bit hi hd hs, he, read_pick hi]
  rw [overlap_bit hi hd hs, read_pick hi, read_pick hi]

theorem threshold_bit (hi : i < rows) (hd : d < 29) (first rev : Bool) (k : ℕ) :
    (threshold first rev d k).testBit i = true ↔
      k < (if rev then -measure (item i) first d else measure (item i) first d).val := by
  rw [threshold, small_eq, small_eq]
  let c := measure (item i) first d
  have hc : c.val < 5 := ZMod.val_lt _
  cases rev
  · change (Plane.anyBit _ _).testBit i = true ↔ k < c.val
    rw [Plane.anyBit_iff]
    constructor
    · rintro ⟨j, hj, he⟩
      have ht : c.val = 4 - j := (component_bit hi hd (by omega) first).mp he
      omega
    intro h
    exact ⟨4 - c.val, by omega, (component_bit hi hd (by omega) first).mpr
      (show c.val = _ by omega)⟩
  change (Plane.anyBit _ _).testBit i = true ↔ k < (-c).val
  rw [Plane.anyBit_iff, show (-c).val = (5 - c.val) % 5 from
    (by decide : ∀ z : ZMod 5, (-z).val = (5 - z.val) % 5) c]
  constructor
  · rintro ⟨j, hj, he⟩
    have ht : c.val = 1 + j := (component_bit hi hd (by omega) first).mp he
    omega
  intro h
  exact ⟨c.val - 1, by omega, (component_bit hi hd (by omega) first).mpr
    (show c.val = _ by omega)⟩

theorem key_column (hi : i < rows) (d s n : ℕ) :
    (keyColumn d s n).testBit i = test (item i) d (s.testBit i) n := by
  have he (m : ℕ) : (↑((d * m) % 29) : ZMod 29) = d * (m : ZMod 29) := by
    rw [← Nat.cast_mul, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
  rw [keyColumn, column, choose_bit (row_width hi), test, oriented,
    Bool.eq_iff_iff, decide_eq_true_iff]
  split
  · rw [threshold_bit hi (Nat.mod_lt _ (by decide)), he]
    rfl
  rw [threshold_bit hi (Nat.mod_lt _ (by decide)), he]
  rfl

end ConductorDescent.Triples
