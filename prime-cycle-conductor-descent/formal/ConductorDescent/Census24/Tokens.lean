module

public import ConductorDescent.Census24.Windows
public import ConductorDescent.Census24.Overlaps

/-!
# Two tokens or one per half column

The first twelve slots describe the low half of a split. Each
slot uses three bits. The top bit denotes digit four regardless
of the lower bits. This encoding makes the height automatic.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

open OddCatalog (rank rank_bound rank_high small small_eq)

-- A list of bit columns, each in little-endian chunks.
export Packed (Bank)

/-- Join chunks of 8192 bits. -/
@[expose]
def pieces : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| (pieces xs <<< 8192)

/-- The j-th bit column of the bank. -/
@[expose]
def plane (b : Bank) (j : ℕ) : ℕ := pieces (b.getD j [])

/-- The last bit selects the right member of the parent node. -/
@[expose]
def side (b : Bank) : ℕ := plane b 36

/-- Canonicalize a digit for reuse in kernel computations. -/
@[expose]
def tiny {α : Type} (f : ℕ → α) (i : ℕ) : α :=
  match i with
  | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | _ => f i

/-- The rows with digit d in the indicated slot. -/
@[expose]
def color (b : Bank) (r j d : ℕ) : ℕ := small (fun u => tiny (fun v =>
  let x := plane b u
  let y := plane b (u+12)
  let z := plane b (u+24)
  if v == 0 then flip r (x ||| y ||| z) else if v == 1 then x &&& flip r (y ||| z)
  else if v == 2 then y &&& flip r (x ||| z) else if v == 3 then x &&& y &&& flip r z
  else z) d) j

/-- The two bits of each low multiplicity. -/
@[expose]
def low (b : Bank) (r j d k : ℕ) : ℕ := small (fun u => tiny (fun v =>
  let x := color b r u v
  let y := if r == 6 then color b r (u+6) v else 0
  if k == 0 then x ^^^ y else x &&& y) d) j

/-- Read one slot. -/
@[expose]
def token (x y z : Bool) : ℕ :=
  if z then 4 else if y then if x then 3 else 2 else if x then 1 else 0

/-- Read one of the twelve slots of the i-th row. -/
@[expose]
def slot (b : Bank) (i j : ℕ) : ℕ :=
  token ((plane b j).testBit i) ((plane b (j+12)).testBit i) ((plane b (j+24)).testBit i)

/-- Multiplicity after decoding all tokens of a half column. -/
@[expose]
def lower (b : Bank) (r i : ℕ) : Counts := fun j d =>
  (if slot b i j = d then 1 else 0) + (if r = 6 ∧ slot b i (j+6) = d then 1 else 0)

/-- Height of a five-digit multiset. -/
@[expose]
def height (a : ℕ → ℕ) : ℕ := a 0 + a 1 + a 2 + a 3 + a 4

/-- Two bits representing a number from zero through two. -/
structure PairBits (f : ℕ → ℕ) (i a : ℕ) : Prop where
  bound : a ≤ 2
  first : (f 0).testBit i = a.testBit 0
  second : (f 1).testBit i = a.testBit 1

variable {r j d i : ℕ} {b : Bank}

theorem tiny_eq {α : Type} (f : ℕ → α) (i : ℕ) : tiny f i = f i := by
  unfold tiny
  split <;> rfl

theorem slot_lt (b : Bank) (i j : ℕ) : slot b i j < 5 := by
  exact (show ∀ x y z, token x y z < 5 by decide) _ _ _

theorem color_bit (hi : i < capacity r) (hd : d < 5) :
    (color b r j d).testBit i = decide (slot b i j = d) := by
  have he : ∀ x y z : Bool, ∀ a : Fin 5,
      (if a.val == 0 then !(x || y || z) else if a.val == 1 then x && !(y || z)
       else if a.val == 2 then y && !(x || z) else if a.val == 3 then x && y && !z
       else z) = decide (token x y z = a.val) := by decide
  simp only [color, small_eq, tiny_eq, apply_ite (Nat.testBit · i), flip_bit hi,
    Nat.testBit_or, Nat.testBit_and, slot]
  exact he _ _ _ ⟨d,hd⟩

theorem low_bits (hi : i < capacity r) (hd : d < 5) :
    PairBits (low b r j d) i (lower b r i j d) := by
  have he : ∀ x y : Bool, let v : ℕ := (if x then 1 else 0) + (if y then 1 else 0)
      v ≤ 2 ∧ (x ^^ y) = v.testBit 0 ∧ (x && y) = v.testBit 1 := by decide
  have hy : (if r == 6 then color b r (j+6) d else 0).testBit i =
      decide (r = 6 ∧ slot b i (j+6) = d) := by
    by_cases h : r = 6
    · subst r
      simp [color_bit hi hd]
    simp [h]
  have hx := he (decide (slot b i j = d)) (decide (r = 6 ∧ slot b i (j+6) = d))
  simp only [decide_eq_true_eq] at hx
  unfold lower
  refine ⟨hx.1,?_,?_⟩ <;> simp only [low, small_eq, tiny_eq, beq_self_eq_true, ite_true,
    show (1 == 0) = false by decide, Bool.false_eq_true, ite_false, Nat.testBit_xor,
    Nat.testBit_and, hy, color_bit hi hd]
  · exact hx.2.1
  exact hx.2.2

theorem height_lower (hr : Late r) (b : Bank) (i j : ℕ) :
    height (lower b r i j) = 24/(2*r) := by
  have h : ∀ x y : Fin 5, height (fun d =>
      (if x.val = d then 1 else 0) + (if r = 6 ∧ y.val = d then 1 else 0)) = 24/(2*r) := by
    rcases hr with rfl | rfl <;> decide
  exact h ⟨_,slot_lt b i j⟩ ⟨_,slot_lt b i (j+6)⟩

end Windows

end ConductorDescent.Census24
