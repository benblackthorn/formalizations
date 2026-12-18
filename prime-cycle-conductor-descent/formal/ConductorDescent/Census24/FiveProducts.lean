module

public import ConductorDescent.Census24.ThreeBits

/-!
# A cyclic inner product of length five

Fixing the five inputs of the rotated row lets all terms share
the same bit columns. At height one only a single product can
contribute, and its value is either zero or one.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

/-- Rotate the five multiplicities at a fixed digit difference.
Each multiplicity is represented by two bit columns. -/
@[expose]
def rotate (b : ℕ → Packed.Bits) (d : ℕ)
    (f : Packed.Bits → Packed.Bits → Packed.Bits → Packed.Bits → Packed.Bits → Triple) :=
  if d == 0 then f (b 0) (b 1) (b 2) (b 3) (b 4)
  else if d == 1 then f (b 4) (b 0) (b 1) (b 2) (b 3)
  else if d == 2 then f (b 3) (b 4) (b 0) (b 1) (b 2)
  else if d == 3 then f (b 2) (b 3) (b 4) (b 0) (b 1)
  else f (b 1) (b 2) (b 3) (b 4) (b 0)

/-- Bitwise evaluation of one shifted inner product. -/
@[expose]
def dot (r : ℕ) (u : Triple) (a b : ℕ → Packed.Bits) (d : ℕ) : Triple :=
  rotate b d fun b0 b1 b2 b3 b4 =>
    if r == 6 then
      addProduct (addProduct (addProduct (addProduct (addProduct u
        (a 0) b0) (a 1) b1) (a 2) b2) (a 3) b3) (a 4) b4
    else
      addOne u (Nat.lor (Nat.lor (Nat.land (a 0 0) (b0 0)) (Nat.land (a 1 0) (b1 0)))
        (Nat.lor (Nat.land (a 2 0) (b2 0))
          (Nat.lor (Nat.land (a 3 0) (b3 0)) (Nat.land (a 4 0) (b4 0)))))

variable {r i n d : ℕ} {u : Triple} {a b : ℕ → Packed.Bits} {f g : ℕ → ℕ}

private theorem rotate_eq (hd : d < 5)
    (k : Packed.Bits → Packed.Bits → Packed.Bits → Packed.Bits → Packed.Bits → Triple) :
    rotate b d k =
      k (b ((0+5-d)%5)) (b ((1+5-d)%5)) (b ((2+5-d)%5))
        (b ((3+5-d)%5)) (b ((4+5-d)%5)) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem expansion (f g : ℕ → ℕ) (d : ℕ) :
    innerFive f g d =
      f 0*g ((0+5-d)%5) + f 1*g ((1+5-d)%5) + f 2*g ((2+5-d)%5) +
        f 3*g ((3+5-d)%5) + f 4*g ((4+5-d)%5) := by
  simp only [innerFive, sum_range_succ, range_zero, sum_empty, Nat.zero_add]

private theorem singleton (hf : height f = 1) (hg : height g = 1)
    (ha : ∀ k < 5, PairBits (a k) i (f k)) (hb : ∀ k < 5, PairBits (b k) i (g k)) :
    innerFive f g d ≤ 1 ∧
      let t := fun k => Nat.land (a k 0) (b ((k+5-d)%5) 0)
      (Nat.lor (Nat.lor (t 0) (t 1)) (Nat.lor (t 2) (Nat.lor (t 3) (t 4)))).testBit i =
        decide (innerFive f g d = 1) := by
  have one (k : ℕ) (hk : k < 5) :
      f k * g ((k+5-d)%5) ≤ f k ∧
      (Nat.land (a k 0) (b ((k+5-d)%5) 0)).testBit i =
        decide (f k * g ((k+5-d)%5) = 1) := by
    have hd := Nat.mod_lt (k+5-d) (by decide : 0 < 5)
    have e : ∀ x y : Fin 2, x.val*y.val ≤ x.val ∧
        (x.val.testBit 0 && y.val.testBit 0) = decide (x.val*y.val = 1) := by decide
    rw [Nat.land_eq, Nat.testBit_and, (ha _ hk).first, (hb _ hd).first]
    exact e ⟨_,Nat.lt_succ_of_le ((height_bound _ hk).trans_eq hf)⟩
      ⟨_,Nat.lt_succ_of_le ((height_bound _ hd).trans_eq hg)⟩
  have a0 := one 0 (by decide)
  have a1 := one 1 (by decide)
  have a2 := one 2 (by decide)
  have a3 := one 3 (by decide)
  have a4 := one 4 (by decide)
  unfold height at hf
  rw [expansion]
  refine ⟨by omega,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.lor_eq, Nat.testBit_or, a0.2, a1.2, a2.2, a3.2, a4.2,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem ModEight.dot (hu : ModEight u i n) (hr : Late r) (hd : d < 5)
    (hf : height f = 24/(2*r)) (hg : height g = 24/(2*r))
    (ha : ∀ k < 5, PairBits (a k) i (f k)) (hb : ∀ k < 5, PairBits (b k) i (g k)) :
    ModEight (dot r u a b d) i (n + innerFive f g d) := by
  rw [Windows.dot, rotate_eq hd]
  rcases hr with rfl | rfl
  · rw [expansion, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    have hx (k : ℕ) := hb _ (Nat.mod_lt (k+5-d) (by decide : 0 < 5))
    exact ((((hu.product (ha 0 (by decide)) (hx 0)).product (ha 1 (by decide)) (hx 1)).product
      (ha 2 (by decide)) (hx 2)).product (ha 3 (by decide)) (hx 3)).product
      (ha 4 (by decide)) (hx 4)
  have e := singleton (d := d) hf hg ha hb
  exact hu.one e.2 e.1

end Windows

end ConductorDescent.Census24
