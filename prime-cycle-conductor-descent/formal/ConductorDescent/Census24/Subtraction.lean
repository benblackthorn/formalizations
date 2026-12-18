module

public import ConductorDescent.Census24.Candidates

/-!
# Recovering the complementary half

Subtracting a number at most two needs a single borrow between
the low bits. A parent multiplicity of at least two always
suffices. For a smaller multiplicity test the borrow explicitly.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

/-- The two low bits of the complementary multiplicity. -/
@[expose]
def upper (ps : Batch) (b : Bank) (r j d k : ℕ) : ℕ :=
  let x := low b r j d
  let y := old ps b j d
  if k == 0 then y 0 ^^^ x 0 else y 1 ^^^ x 1 ^^^ (flip r (y 0) &&& x 0)

/-- A negative difference at one coordinate. -/
@[expose]
def under (ps : Batch) (b : Bank) (r j d : ℕ) : ℕ :=
  let x := low b r j d
  let y := old ps b j d
  flip r (y 1 ||| y 2) &&& (x 1 ||| (flip r (y 0) &&& x 0))

/-- Rows with at least one negative difference. -/
@[expose]
def bad (ps : Batch) (b : Bank) (r : ℕ) : ℕ :=
  Plane.anyBit (fun k => under ps b r (k/5) (k%5)) (5*r)

/-- The two bits of a multiplicity in the whole child table. -/
@[expose]
def cells (ps : Batch) (b : Bank) (r j d k : ℕ) : ℕ :=
  if j < r then low b r j d k else upper ps b r (j-r) d k

/-- Parent frame selected by the row. -/
@[expose]
def source (p : Node) (b : Bank) (i : ℕ) := frame p ((side b).testBit i)

/-- Table defined by the selected parent and the low tokens. -/
@[expose]
def decoded (p : Node) (b : Bank) (r i : ℕ) := fill r (source p b i) (lower b r i)

/-- A verified multiplicity table, including the bit representation. -/
structure Written (ps : Batch) (p : Node) (b : Bank) (r i : ℕ) : Prop where
  split : Split r (source p b i) (decoded p b r i)
  bits : ∀ j < 2*r, ∀ d < 5, PairBits (cells ps b r j d) i (decoded p b r i j d)

variable {r a w i j d : ℕ} {ps : Batch} {p : Node} {b : Bank}

private theorem under_false (he : (bad ps b r).testBit i = false)
    (hj : j < r) (hd : d < 5) : (under ps b r j d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  have hb : (bad ps b r).testBit i = true :=
    Plane.anyBit_iff.mpr ⟨5*j+d,by omega,by
      rw [show (5*j+d)/5 = j by omega, show (5*j+d)%5 = d by omega]
      exact ht⟩
  rw [hb] at he
  contradiction

private theorem under_valid (h : Here ps a w p) (hi : i < w) (ha : a+i < capacity r)
    (hp : Regular r (source p b (a+i))) (he : (bad ps b r).testBit (a+i) = false)
    (hj : j < r) (hd : d < 5) :
    lower b r (a+i) j d ≤ field (source p b (a+i) j) d := by
  have table : ∀ t : Fin 6, ∀ x : Fin 3,
      (!(t.val.testBit 1 || t.val.testBit 2) &&
        (x.val.testBit 1 || (!t.val.testBit 0 && x.val.testBit 0))) = false →
        x.val ≤ t.val := by decide
  have hx := low_bits (j := j) (b := b) ha hd
  have ht := (hp j hj).2.2 d hd
  have hc := under_false he hj hd
  apply table ⟨_,Nat.lt_succ_of_le ht⟩ ⟨_,Nat.lt_succ_of_le hx.bound⟩
  simp only [under, Nat.testBit_and, flip_bit ha, Nat.testBit_or, hx.first, hx.second,
    h.old_bit hi hd (by decide : 0 < 3), h.old_bit hi hd (by decide : 1 < 3),
    h.old_bit hi hd (by decide : 2 < 3)] at hc
  exact hc

private theorem upper_bits (hr : Late r) (h : Here ps a w p) (hi : i < w)
    (ha : a+i < capacity r) (hp : Regular r (source p b (a+i)))
    (he : (bad ps b r).testBit (a+i) = false)
    (hs : Split r (source p b (a+i)) (decoded p b r (a+i)))
    (hj : j < r) (hd : d < 5) :
    PairBits (upper ps b r j d) (a+i) (decoded p b r (a+i) (j+r) d) := by
  have table : ∀ t : Fin 6, ∀ x : Fin 3, x.val ≤ t.val →
      (t.val.testBit 0 ^^ x.val.testBit 0) = (t.val-x.val).testBit 0 ∧
      (t.val.testBit 1 ^^ x.val.testBit 1 ^^ (!t.val.testBit 0 && x.val.testBit 0)) =
        (t.val-x.val).testBit 1 := by decide
  have hx := low_bits (j := j) (b := b) ha hd
  have ht := (hp j hj).2.2 d hd
  have hc := table ⟨_,Nat.lt_succ_of_le ht⟩ ⟨_,Nat.lt_succ_of_le hx.bound⟩
    (under_valid h hi ha hp he hj hd)
  refine ⟨hs.bound hr (by omega) hd,?_,?_⟩ <;>
    simp only [upper, beq_self_eq_true, ite_true, show (1 == 0) = false by decide,
      Bool.false_eq_true, ite_false, Nat.testBit_xor, Nat.testBit_and, flip_bit ha,
      hx.first, hx.second, h.old_bit hi hd (by decide : 0 < 3),
      h.old_bit hi hd (by decide : 1 < 3), decoded, fill, show ¬j+r < r by omega,
      Nat.add_sub_cancel]
  · exact hc.1
  exact hc.2

theorem written (hr : Late r) (h : Here ps a w p) (hi : i < w) (ha : a+i < capacity r)
    (hp : Regular r (source p b (a+i))) (he : (bad ps b r).testBit (a+i) = false) :
    Written ps p b r (a+i) := by
  have hs := split_fill hr hp (fun j _ => height_lower hr b (a+i) j)
    (fun _ hj _ hd => under_valid h hi ha hp he hj hd)
  refine ⟨hs,?_⟩
  intro j hj d hd
  by_cases hl : j < r
  · have hlow : cells ps b r j d = low b r j d := by funext k; simp [cells, hl]
    rw [hlow, decoded, fill, ite_eq_left hl]
    exact low_bits ha hd
  have hhigh : cells ps b r j d = upper ps b r (j-r) d := by funext k; simp [cells, hl]
  have hu := upper_bits (j := j-r) hr h hi ha hp he hs (by omega) hd
  rw [Nat.sub_add_cancel (by omega : r ≤ j)] at hu
  rw [hhigh]
  exact hu

end Windows

end ConductorDescent.Census24
