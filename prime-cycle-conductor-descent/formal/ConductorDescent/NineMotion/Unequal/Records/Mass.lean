module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Family

/-!
# Reading the mass test

The opposite product has at most twenty-five positions. A
difference requiring two charges costs at least ten positions
across both products.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Pentagon.Binary Triples Nineteen.SignedKeys Finset
open Twin renaming Triple → Record

/-- Charge each occupied lag once and each multiplicity above five once more. -/
@[expose]
def mass (U V : Part) : ℕ :=
  (differenceSet U V).card + (univ.filter fun t => 5 < differenceCount U V t).card

/-- The available budget depends on the second factor. -/
@[expose]
def limit (V : Part) : ℕ := if V.card = 9 then 23 else 25

/-- The three masks encoded in a row. -/
@[expose]
def record (P : Bank) (i : ℕ) : Record :=
  (read (field P 58) i, read (field P 29) i, read (field P 0) i)

variable {i j d n t r : ℕ} {U V : ℕ → ℕ} {P : Bank}

theorem overlap (A B : Part) (t : ZMod 29) :
    differenceCount A B t = (B.filter fun x => x + t ∈ A).card := by
  rw [differenceCount]
  symm
  apply card_bij (fun x _ => (x+t,x))
  · intro x hx
    obtain ⟨hb, ha⟩ := mem_filter.mp hx
    exact mem_differenceFibre.mpr ⟨⟨ha, hb⟩, by simp⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  rintro ⟨x,y⟩ h
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_differenceFibre.mp h
  change x - y = t at he
  have hh : y+t = x := by rw [← he, add_sub_cancel]
  exact ⟨y, mem_filter.mpr ⟨hb, by rwa [hh]⟩, Prod.ext hh rfl⟩

theorem binary_value {xs : List ℕ} (h : tally i xs < 2 ^ d) :
    value (binary xs) d i = tally i xs := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < d
  · rw [read_bit _ _ hj, binary_bit]
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ j by omega)
  rw [Nat.testBit_lt_two_pow ((read_lt _ _ _).trans_le hl),
    Nat.testBit_lt_two_pow (h.trans_le hl)]

theorem cells_bound (U V : ℕ → ℕ) (t i : ℕ) : tally i (cells U V t) < 2 ^ 5 := by
  have h := Capacity.tally_bound i (cells U V t)
  rw [cells, List.length_map, List.length_range] at h
  unfold cells
  omega

theorem cells_tally (U V : ℕ → ℕ) (i : ℕ) (ht : t < 29) :
    tally i (cells U V t) = differenceCount (read U i) (read V i) t := by
  rw [cells, counts, overlap]
  apply congrArg Finset.card
  ext x
  rw [mem_read, Nat.testBit_and, Bool.and_eq_true, mem_filter, mem_read, mem_read,
    ZMod.val_add, ZMod.val_natCast_of_lt ht, and_comm]

theorem above_bit (hi : i < width) (hr : r < 32) (ht : t < 29) :
    (above U V r t).testBit i = true ↔ r < differenceCount (read U i) (read V i) t := by
  rw [above, polarity hi, binary_value (cells_bound _ _ _ _), read_fill hi hr,
    cells_tally U V i ht]

theorem load_tally (P : Bank) (hi : i < width) :
    tally i (load P) = mass (record P i).2.1 (record P i).2.2 := by
  rw [load, tally_append, counts, counts, mass]
  congr 2
  · ext t
    rw [mem_read, above_bit hi (by decide) t.val_lt, ZMod.natCast_zmod_val, differenceCount_pos]
    rfl
  ext t
  rw [mem_read, above_bit hi (by decide) t.val_lt, ZMod.natCast_zmod_val,
    mem_filter, and_iff_right (mem_univ _)]
  rfl

theorem exceeds_bit (hi : i < width) (ht : t < 64) :
    (exceeds P t).testBit i = true ↔ t < mass (record P i).2.1 (record P i).2.2 := by
  have h : tally i (load P) < 2 ^ 6 := (Capacity.tally_bound _ _).trans_lt (by
    rw [load, List.length_append, List.length_map, List.length_map, List.length_range]
    decide)
  rw [exceeds, polarity hi, binary_value h, read_fill hi ht, load_tally P hi]

theorem keep_bit (hi : i < n) (hn : n ≤ width) :
    (keep P n).testBit i = true ↔ mass (record P i).2.1 (record P i).2.2 ≤
      limit (record P i).2.2 := by
  have hw := hi.trans_le hn
  rw [keep, outside_bit, and_iff_right hi, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and,
    Bool.and_eq_true, size, bit_size hw (by decide), exceeds_bit hw (by decide),
    exceeds_bit hw (by decide), limit]
  simp only [record]
  by_cases h : (read (field P 0) i).card = 9 <;> simp [h]
  omega

theorem charge_bound {A B C D : Part} (ha : A.card ≤ 5) (hb : B.card = 5)
    (hc : C.card = 10) (hd : D.card ≤ 10)
    (h : ∀ t, 5 ∣ differenceCount A B t + differenceCount C D t) :
    mass C D ≤ limit D := by
  have hh : (univ.filter fun t => 0 < differenceCount C D t) = differenceSet C D := by
    ext t
    rw [mem_filter, and_iff_right (mem_univ _), differenceCount_pos]
  have hm : 5 * mass C D ≤ ∑ t, (differenceCount A B t + differenceCount C D t) := by
    rw [mass, ← hh, card_filter, card_filter, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun t _ => ?_
    have := h t
    split_ifs <;> omega
  rw [sum_add_distrib, differenceCount_total (subset_univ _),
    differenceCount_total (subset_univ _), hb, hc] at hm
  unfold limit
  split <;> omega

end ConductorDescent.NineMotion.Unequal
