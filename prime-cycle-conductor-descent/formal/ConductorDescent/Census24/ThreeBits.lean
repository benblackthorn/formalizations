module

public import ConductorDescent.Census24.Subtraction

/-!
# Accumulating products modulo eight

For inputs in zero through two, each product is zero or a power
of two. A carry out of the units place therefore cannot coincide
with the second bit of a product.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

export Packed (Triple)

/-- Read the three low bits at row i, least significant bit first. -/
structure ModEight (u : Triple) (i n : ℕ) : Prop where
  first : u.1.testBit i = n.testBit 0
  second : u.2.1.testBit i = n.testBit 1
  third : u.2.2.testBit i = n.testBit 2

/-- Add the product of two multiplicities. -/
@[expose]
def addProduct (u : Triple) (a b : ℕ → ℕ) : Triple :=
  let x := Nat.land (a 0) (b 0)
  let y := Nat.lor (Nat.land (a 0) (b 1)) (Nat.land (a 1) (b 0))
  let z := Nat.land (a 1) (b 1)
  let c := Nat.land u.1 x
  let w := Nat.lor y c
  (Nat.xor u.1 x, Nat.xor u.2.1 w, Nat.xor (Nat.xor u.2.2 z) (Nat.land w u.2.1))

/-- The shorter addition when the new term is zero or one. -/
@[expose]
def addOne (u : Triple) (c : ℕ) : Triple :=
  (Nat.xor u.1 c, Nat.xor u.2.1 (Nat.land c u.1),
    Nat.xor u.2.2 (Nat.land (Nat.land c u.1) u.2.1))

/-- Read the k-th bit column of a triple. -/
@[expose]
def read (u : Triple) (k : ℕ) : ℕ :=
  if k == 0 then u.1 else if k == 1 then u.2.1 else u.2.2

variable {a b : ℕ → ℕ} {u : Triple} {i n x y c k : ℕ}

theorem low_mod (n : ℕ) (hk : k < 3) : (n%8).testBit k = n.testBit k := by
  rw [show 8 = 2^3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]

theorem low_add (n t : ℕ) (hk : k < 3) :
    (n%8+t).testBit k = (n+t).testBit k := by
  rw [← low_mod _ hk, Nat.mod_add_mod, low_mod _ hk]

theorem ModEight.product (hu : ModEight u i n) (ha : PairBits a i x) (hb : PairBits b i y) :
    ModEight (addProduct u a b) i (n+x*y) := by
  have table : ∀ v : Fin 8, ∀ p q : Fin 3,
      let f := p.val.testBit
      let g := q.val.testBit
      let t := v.val.testBit
      let j := f 0 && g 0
      let h := (f 0 && g 1) || (f 1 && g 0) || (t 0 && j)
      let z := f 1 && g 1
      let s := (v.val+p.val*q.val).testBit
      (t 0 ^^ j) = s 0 ∧ (t 1 ^^ h) = s 1 ∧ (t 2 ^^ z ^^ (h && t 1)) = s 2 := by
    decide +kernel
  have e := table ⟨n%8,by omega⟩ ⟨x,Nat.lt_succ_of_le ha.bound⟩ ⟨y,Nat.lt_succ_of_le hb.bound⟩
  dsimp only at e
  simp only [low_add n _ (by decide : 0 < 3), low_add n _ (by decide : 1 < 3),
    low_add n _ (by decide : 2 < 3), low_mod n (by decide : 0 < 3),
    low_mod n (by decide : 1 < 3), low_mod n (by decide : 2 < 3)] at e
  constructor <;>
    simp only [addProduct, Nat.xor_eq, Nat.land_eq, Nat.lor_eq, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_xor, hu.first, hu.second, hu.third,
      ha.first, ha.second, hb.first, hb.second]
  · exact e.1
  · exact e.2.1
  exact e.2.2

theorem ModEight.one (hu : ModEight u i n) (hc : c.testBit i = decide (x = 1))
    (hx : x ≤ 1) : ModEight (addOne u c) i (n+x) := by
  have table : ∀ v : Fin 8, ∀ p : Fin 2,
      let t := v.val.testBit
      let h := decide (p.val = 1)
      let s := (v.val+p.val).testBit
      (t 0 ^^ h) = s 0 ∧ (t 1 ^^ (h && t 0)) = s 1 ∧ (t 2 ^^ (h && t 0 && t 1)) = s 2 := by
    decide +kernel
  have e := table ⟨n%8,by omega⟩ ⟨x,Nat.lt_succ_of_le hx⟩
  dsimp only at e
  simp only [low_add n _ (by decide : 0 < 3), low_add n _ (by decide : 1 < 3),
    low_add n _ (by decide : 2 < 3), low_mod n (by decide : 0 < 3),
    low_mod n (by decide : 1 < 3), low_mod n (by decide : 2 < 3)] at e
  constructor <;>
    simp only [addOne, Nat.xor_eq, Nat.land_eq, Nat.testBit_and, Nat.testBit_xor,
      hu.first, hu.second, hu.third, hc]
  · exact e.1
  · exact e.2.1
  exact e.2.2

theorem ModEight.read_bit (hu : ModEight u i n) (hk : k < 3) :
    (read u k).testBit i = n.testBit k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact hu.first
  · exact hu.second
  exact hu.third

end Windows

end ConductorDescent.Census24
