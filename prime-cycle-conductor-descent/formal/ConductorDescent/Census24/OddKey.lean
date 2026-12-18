module

public import ConductorDescent.Census24.OddSignsMatch

/-!
# Combining the parity pattern and the oriented sum

Use the additive inverse of the sum on the second row. The
resulting integer keys therefore have to coincide. Only their
low forty-four bits are used.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

/-- Truncating a key can only retain additional pairs. -/
@[expose]
def key (q : ℕ) (second : Bool) (b : Block) : ℕ :=
  let xs := oriented q b
  let s := xs.sum%q
  let t := if second then (q-s)%q else s
  ((bits xs <<< 6) + t) &&& (2^44-1)

variable {q : ℕ} [NeZero q] {hq : q.Coprime 5} {u v : Word q} {d : ZMod 5}
  {b c : Block}

private theorem reversed_sum {l : List ℕ} (h : Realizes hq u d l) :
    (↑(reverse q l).sum : ZMod q) = -∑ x, (pick hq u d x : ZMod q)*x := by
  have he (x : ZMod q) :
      (↑(if x.val == 0 then 0 else q-x.val : ℕ) : ZMod q) = -x := by
    rw [show (if x.val == 0 then 0 else q-x.val : ℕ) = (-x).val by
      simp only [beq_iff_eq, ZMod.val_eq_zero, ZMod.neg_val], ZMod.natCast_zmod_val]
  rw [reverse, Nat.cast_list_sum, List.map_map, h.sum, ← sum_neg_distrib]
  simp only [Function.comp_apply, he, nsmul_eq_mul, mul_neg]

theorem Describes.value (h : Describes hq u d b) :
    (↑(oriented q b).sum : ZMod q) = difference hq u d := by
  rw [oriented, List.sum_append, Nat.cast_add, reversed_sum h.2,
    Nat.cast_list_sum, h.1.sum, difference, sub_eq_add_neg]
  simp only [ZMod.natCast_zmod_val, nsmul_eq_mul]

private theorem inverse (n : ℕ) :
    (q - n%q)%q = (-(n : ZMod q)).val := by
  rw [ZMod.neg_val, ZMod.val_natCast]
  have ht : n%q = 0 ↔ (n : ZMod q) = 0 := by
    rw [← ZMod.val_natCast, ZMod.val_eq_zero]
  by_cases hn : (n : ZMod q) = 0
  · rw [ite_eq_left hn, ht.mpr hn, Nat.sub_zero, Nat.mod_self]
  have hh : n%q ≠ 0 := mt ht.mp hn
  have hq' : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ite_eq_right hn, Nat.mod_eq_of_lt (by omega)]

theorem key_match (hu : Describes hq u d b) (hv : Describes hq v d c)
    (hc : Complete u) (hd : Complete v) (hp : Pooled u v)
    (ha : Profile (reduce q ∘ u)) (hb : Profile (reduce q ∘ v))
    [Fact q.Prime] : key q false b = key q true c := by
  have he := bits_match hu hv (equal_bits hq hc hd hp ha hb d)
  have hs : (oriented q b).sum%q = (q-(oriented q c).sum%q)%q := by
    rw [inverse, ← ZMod.val_natCast, hu.value, hv.value, opposite_sum hq hc hd hp ha hb d]
  simp only [key, Bool.false_eq_true, ite_false, ite_true, he, hs]

end Parity

end ConductorDescent.Census24.OddLabels
