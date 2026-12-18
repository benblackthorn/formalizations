module

public import ConductorDescent.Census24.FiveProducts

/-!
# A three-bit count for one lag and digit difference

The right side is compared by subtracting its count from the
prescribed pooled total. All operations use only the low bits.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

open DigitCheck (mask)

open OddCatalog (rank rank_bound rank_high small small_eq)

/-- Sum the first n cyclic inner products. -/
@[expose]
def tally (g : ℕ → ℕ → Packed.Bits) (r s d : ℕ) : ℕ → Triple
  | 0 => (0,0,0)
  | j+1 => dot r (tally g r s d j) (small g j)
      (small g (Nat.mod (Nat.add j s) (Nat.mul 2 r))) d

/-- A constant column indicating the k-th bit of the desired count. -/
@[expose]
def constant (r n k : ℕ) := if n.testBit k then mask (capacity r) else 0

/-- The three low bits of a difference, using two borrows. -/
@[expose]
def inverse (r n : ℕ) (u : Triple) (k : ℕ) : ℕ :=
  let t := constant r n
  let x := flip r (t 0) &&& u.1
  let y := flip r (t 1) &&& (u.2.1 ||| x) ||| (u.2.1 &&& x)
  if k == 0 then t 0 ^^^ u.1 else if k == 1 then t 1 ^^^ u.2.1 ^^^ x
  else t 2 ^^^ u.2.2 ^^^ y

/-- The representative in zero through seven of a difference. -/
@[expose]
def remainder (n x : ℕ) : ℕ := (n%8+8-x%8)%8

variable {ps : Batch} {p : Node} {b : Bank} {r i n x k s d : ℕ} {u : Triple}

theorem Written.tally_ok (hw : Written ps p b r i) (hr : Late r) (hs : s < 2*r) (hd : d < 5) :
    ModEight (tally (cells ps b r) r s d (2*r)) i (overlap (2*r) (decoded p b r i) s d) := by
  have hp : 0 < 2*r := by omega
  unfold overlap
  suffices h : ∀ k ≤ 2*r, ModEight (tally (cells ps b r) r s d k) i
      (∑ j ∈ range k, innerFive (decoded p b r i j) (decoded p b r i ((j+s)%(2*r))) d) from
    h _ le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [range_zero, sum_empty]
    constructor <;> simp [tally]
  | succ j ih =>
    have ht := Nat.mod_lt (j+s) hp
    rw [tally, small_eq, small_eq, sum_range_succ]
    exact (ih (by omega)).dot hr hd (hw.split.size j hk) (hw.split.size _ ht)
      (hw.bits _ hk) (hw.bits _ ht)

private theorem constant_bit (hi : i < capacity r) (n k : ℕ) :
    (constant r n k).testBit i = n.testBit k := by
  unfold constant
  split <;> simp_all [mask, Nat.testBit_two_pow_sub_one]

theorem ModEight.inverse_bit (hu : ModEight u i x) (hi : i < capacity r) (hk : k < 3) :
    (inverse r n u k).testBit i = (remainder n x).testBit k := by
  have table : ∀ t v : Fin 8, ∀ j : Fin 3,
      let y := t.val.testBit
      let z := v.val.testBit
      let a := !y 0 && z 0
      let c := (!y 1 && (z 1 || a)) || (z 1 && a)
      (if j.val == 0 then y 0 ^^ z 0 else if j.val == 1 then y 1 ^^ z 1 ^^ a
      else y 2 ^^ z 2 ^^ c) = ((t.val+8-v.val)%8).testBit j.val := by decide +kernel
  have he := table ⟨n%8,by omega⟩ ⟨x%8,by omega⟩ ⟨k,hk⟩
  dsimp only at he
  simp only [low_mod _ (by decide : 0 < 3), low_mod _ (by decide : 1 < 3),
    low_mod _ (by decide : 2 < 3)] at he
  simp only [inverse, apply_ite (Nat.testBit · i), Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_or, flip_bit hi, constant_bit hi, hu.first, hu.second, hu.third]
  exact he

theorem remainder_sum (hx : n+x = s) (hk : k < 3) :
    (remainder s x).testBit k = n.testBit k := by
  rw [show remainder s x = n%8 by unfold remainder; omega, low_mod _ hk]

end Windows

end ConductorDescent.Census24
