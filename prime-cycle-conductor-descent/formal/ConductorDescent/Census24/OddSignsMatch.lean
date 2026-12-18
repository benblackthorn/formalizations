module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Census24.OddTriples

/-!
# An integer key for the two matching conditions

The bits of the label list record multiplicities modulo two.
To the two triples of a block attach the bit pattern of the
first triple together with the negated second triple.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

/-- Bit j records the parity of the number of j's. -/
@[expose]
def bits : List ℕ → ℕ
  | [] => 0
  | i::is => Nat.xor (Nat.shiftLeft 1 i) (bits is)

/-- Negate canonical residues. -/
@[expose]
def reverse (q : ℕ) (l : List ℕ) := l.map fun x => if x == 0 then 0 else q-x

/-- Orient the occurrences at the opposite digit by negating their labels. -/
@[expose]
def oriented (q : ℕ) (b : Block) := b.1 ++ reverse q b.2

variable {q : ℕ} {hq : q.Coprime 5} {u v : Word q} {d : ZMod 5} {b c : Block}

/-- A block for one pair of opposite projected digits. -/
@[expose]
def Describes (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) (b : Block) : Prop :=
  Realizes hq u d b.1 ∧ Realizes hq u (-d) b.2

private theorem test (l : List ℕ) (i : ℕ) :
    (bits l).testBit i = decide (l.count i % 2 = 1) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    change ((1 <<< a) ^^^ bits l).testBit i = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow, ih, List.count_cons]
    by_cases ha : a = i
    · subst a
      rw [Bool.eq_iff_iff]
      simp only [decide_true, Bool.true_xor, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, beq_self_eq_true, ite_true]
      omega
    simp [ha]

variable [NeZero q]

private theorem reverse_val (xs : Slots q) :
    reverse q (xs.map ZMod.val) = (xs.map Neg.neg).map ZMod.val := by
  simp only [reverse, List.map_map, Function.comp_def, ZMod.neg_val, beq_iff_eq,
    ZMod.val_eq_zero]

private theorem Describes.count (h : Describes hq u d b) (x : ZMod q) :
    (oriented q b).count x.val = paired hq u d x := by
  obtain ⟨⟨s,hs,ha⟩,t,ht,hb⟩ := h
  rw [oriented, ← hs, ← ht, reverse_val, List.count_append,
    List.count_map_of_injective _ _ (ZMod.val_injective q),
    List.count_map_of_injective _ _ (ZMod.val_injective q)]
  have he := List.count_map_of_injective t Neg.neg neg_injective (-x)
  rw [neg_neg] at he
  rw [he, ha, hb, paired]

private theorem Describes.bound (h : Describes hq u d b) (i : ℕ) (hi : q ≤ i) :
    (oriented q b).count i = 0 := by
  obtain ⟨⟨s,hs,_⟩,t,ht,_⟩ := h
  rw [oriented, ← hs, ← ht, reverse_val, ← List.map_append]
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
  exact hi.not_gt (hx ▸ ZMod.val_lt x)

theorem bits_match (hu : Describes hq u d b) (hv : Describes hq v d c)
    (he : ∀ x, paired hq u d x % 2 = paired hq v d x % 2) :
    bits (oriented q b) = bits (oriented q c) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [test, test]
  by_cases hi : i < q
  · have hx := hu.count (↑i)
    have hy := hv.count (↑i)
    rw [ZMod.val_natCast_of_lt hi] at hx hy
    rw [hx, hy, he]
  rw [hu.bound i (le_of_not_gt hi), hv.bound i (le_of_not_gt hi)]

end Parity

end ConductorDescent.Census24.OddLabels
