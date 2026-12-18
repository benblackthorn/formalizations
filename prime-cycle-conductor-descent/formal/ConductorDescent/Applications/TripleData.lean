module

public import ConductorDescent.Applications.TripleVerify

/-!
# The checks imply admissibility

A five-state walk reads the residue of each directed count.
Agreement at every lag implies balance, while the two size
walks determine the allowed cardinalities.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

variable {i d s : ℕ}

theorem row_width (h : i < rows) : i < width := lt_of_lt_of_le h (by decide)

theorem edge_val (S T : Part) (t : ZMod 29) :
    (edge S T t).val = (∑ x, if x ∈ S ∧ x + t ∈ T then 1 else 0) % 5 := by
  rw [← ZMod.val_natCast (n := 5)]
  apply congrArg ZMod.val
  rw [edge, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S <;> by_cases hy : x + t ∈ T <;> simp [ink, hx, hy]

theorem overlap_bit (hi : i < rows) (hd : d < 29) (hs : s < 5) (A B : ℕ → ℕ) :
    (overlap A B d s).testBit i = true ↔ (edge (read A i) (read B i) d).val = s := by
  rw [overlap, small_eq, small_eq, walk_bit (row_width hi) (by simp) hs,
    sum_sites, edge_val]
  simp only [mem_read, ZMod.val_add, ZMod.val_natCast_of_lt hd, Nat.testBit_and,
    Bool.and_eq_true]

private theorem balanced (hi : i < rows) : Balanced (read left i) (read right i) := by
  intro t
  have h : (unbalanced.testBit i) = false := by rw [balance_check, Nat.zero_testBit]
  let s := (edge (read left i) (read right i) t).val
  have hs : s < 5 := ZMod.val_lt _
  have he : ¬(overlap left right t.val s ^^^ overlap right left t.val s).testBit i = true := by
    intro he
    exact Bool.eq_false_iff.mp h (Plane.anyBit_iff.mpr ⟨_, t.val_lt,
      Plane.anyBit_iff.mpr ⟨_, hs, he⟩⟩)
  have hx : (overlap left right t.val s).testBit i = true := by
    rw [overlap_bit hi t.val_lt hs, ZMod.natCast_zmod_val]
  rw [Nat.testBit_xor, hx, Bool.true_xor, Bool.not_eq_true'] at he
  have hy := (overlap_bit hi t.val_lt hs right left).mp (Bool.eq_true_of_not_eq_false he)
  rw [ZMod.natCast_zmod_val] at hy
  exact ZMod.val_injective _ hy.symm

private theorem sizes_of_check (hi : i < rows) :
    Fits (read left i).card (read right i).card := by
  have h := DigitCheck.mask_bit hi
  rw [← data_check.1] at h
  simp only [legalSizes, sizes, show ¬(4 : ℕ) = 9 by decide,
    show ¬(4 : ℕ) = 5 by decide, show ¬(5 : ℕ) = 9 by decide,
    ite_true, ite_false, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    or_assoc] at h
  simp only [bit_size (row_width hi) (by decide : 4 < 30),
    bit_size (row_width hi) (by decide : 5 < 30), bit_size (row_width hi) (by decide : 9 < 30),
    bit_size (row_width hi) (by decide : 10 < 30), bit_size (row_width hi) (by decide : 14 < 30),
    bit_size (row_width hi) (by decide : 15 < 30), bit_size (row_width hi) (by decide : 19 < 30),
    bit_size (row_width hi) (by decide : 20 < 30)] at h
  exact h

theorem item_admits (hi : i < rows) : Admits (item i).1.1 (item i).1.2 := by
  refine ⟨sizes_of_check hi, Finset.disjoint_left.mpr ?_, balanced hi⟩
  intro x hx hy
  have he : (Plane.anyBit (fun j => left j &&& right j) 29).testBit i = true := by
    refine Plane.anyBit_iff.mpr ⟨_, x.val_lt, ?_⟩
    rw [Nat.testBit_and, mem_read.mp hx, mem_read.mp hy]
    rfl
  rw [data_check.2.1, Nat.zero_testBit] at he
  exact Bool.false_ne_true he

theorem item_reduced (hi : i < rows) : Reduced (item i).1.1 := by
  constructor
  · have h := (item_admits hi).sizes
    exact h.elim (fun he => .inl he.1) (fun he => .inr (he.imp And.left And.left))
  · apply bit_center (row_width hi)
    have h := DigitCheck.mask_bit hi
    rw [← data_check.2.2.1, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  · apply bit_least (row_width hi)
    rw [data_check.2.2.2.1, Nat.zero_testBit]

theorem item_role (i : ℕ) : (item i).2 < 3 := by
  unfold item role
  dsimp
  split <;> try split
  all_goals decide

end ConductorDescent.Triples
