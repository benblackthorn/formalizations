module

public import ConductorDescent.Applications.MotionBits
public import ConductorDescent.Applications.MotionBinary
public import ConductorDescent.Applications.MotionOrientation

/-!
# The second bit when a parity class is constant

Read the high bit as a relative sign on the remaining class.
Its squared distances and its skew product with the low bit
are functions of the directed difference, up to a telescoping
term in the skew product.
-/

public section

namespace ConductorDescent.Refinement

open Motion

/-- The parity bit. -/
@[expose]
def low (x : ℤ) : Bool := decide (x % 2 = 1)

/-- The high bit of a code modulo four. -/
@[expose]
def high (x : ℤ) : Bool := decide (2 ≤ x % 4)

/-- Outside class b the high bit equals e. -/
@[expose]
def Simple (U : Heights) (b e : Bool) : Prop :=
  ∀ i, low (U i) = b ∨ high (U i) = e

/-- Mask for the odd class. -/
@[expose]
def bit (x : ℤ) : ZMod 5 := if low x then 1 else 0

/-- Relative sign on the selected class and zero outside it. -/
@[expose]
def weight (b e : Bool) (x : ℤ) : ZMod 5 :=
  if low x = b then if high x = e then 1 else -1 else 0

/-- The ordinary parity mask. -/
@[expose]
def parity (U : Heights) : ResidueWord := fun i => bit (U i)

/-- Signed mask for the selected parity. -/
@[expose]
def signedMask (U : Heights) (b e : Bool) : ResidueWord := fun i => weight b e (U i)

/-- All nonzero entries agree. -/
@[expose]
def Constant (u : ResidueWord) : Prop := ∀ i j, u i ≠ 0 → u j ≠ 0 → u i = u j

/-- Weight giving the skew equation. -/
@[expose]
def turn (d : ℤ) : ZMod 5 := if d = 1 then -1 else if d = 3 then 1 else 0

/-- Squared distance between relative signs. -/
@[expose]
def distance (d : ℤ) : ZMod 5 := if d = 0 then 0 else if d = 2 then 4 else 1

private theorem scalar : ∀ (i j : Fin 4) (b e : Bool),
    (low i.val = b ∨ high i.val = e) → (low j.val = b ∨ high j.val = e) →
    let x : ℤ := i.val
    let y : ℤ := j.val
    (bit x - bit y) ^ 2 = bit ((x - y) % 4) ∧
    (weight b e x - weight b e y) ^ 2 = distance ((x - y) % 4) ∧
    weight b e x * bit y - bit x * weight b e y =
      turn ((x - y) % 4) + (if b then weight b e x - weight b e y else 0) ∧
    (x % 2 = y % 2 → (weight b e x ≠ 0 → weight b e y ≠ 0 →
      weight b e x = weight b e y) → x % 4 = y % 4) := by
  decide +kernel

variable {U : Heights} {b e : Bool}

theorem Simple.values (hs : Simple U b e) (hu : FourCodes U) (i j : CyclicTime 29) :
    let d := (U i - U j) % 4
    let w := signedMask U b e
    (parity U i - parity U j) ^ 2 = bit d ∧
    (w i - w j) ^ 2 = distance d ∧
    w i * parity U j - parity U i * w j =
      turn d + (if b then w i - w j else 0) ∧
    (U i % 2 = U j % 2 → (w i ≠ 0 → w j ≠ 0 → w i = w j) → U i % 4 = U j % 4) := by
  let f (k : CyclicTime 29) : Fin 4 := ⟨(U k).toNat, by have := hu k; omega⟩
  have he (k) : ((f k).val : ℤ) = U k := Int.toNat_of_nonneg (hu k).1
  have h := scalar (f i) (f j) b e
  simp only [he] at h
  exact h (hs i) (hs j)

theorem Simple.unsplit (hs : Simple U b e) (hu : FourCodes U)
    (h : Constant (signedMask U b e)) : Unsplit 4 U := by
  intro i j he
  exact (hs.values hu i j).2.2.2 he (h i j)

theorem parity_eq (U : Heights) :
    parity U = reduction (signed (oddSites U) 1) := by
  funext i
  simp [parity, bit, low, reduction, signed, odd_mem, Int.odd_iff]

end ConductorDescent.Refinement
