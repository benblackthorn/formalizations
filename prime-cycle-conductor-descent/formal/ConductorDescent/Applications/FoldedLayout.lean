module

public import ConductorDescent.Applications.FoldedSites

/-!
# Two independent choices of sites

Repeat a whole block before making the second choice. At the
final position each pair of choices represents the union of a
lower subset and an upper subset.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

open Unequal (selection cut freeSites)
open DigitCheck (repeatBits repeat_bit)

/-- Repeat a column block once for each index of the next choice. -/
@[expose]
def repeatBlock (w d : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  small (fun j => repeatBits w d (x j)) i

/-- Columns restricted to the lower sites. -/
@[expose]
def firstHalf (x : ℕ → ℕ) (i : ℕ) : ℕ := if i < 15 then x i else 0

/-- Columns restricted to the upper sites. -/
@[expose]
def secondHalf (x : ℕ → ℕ) (i : ℕ) : ℕ := if i < 15 then 0 else x i

/-- Union in each row of two lists of masks. -/
@[expose]
def merge (x y : ℕ → ℕ) (i : ℕ) : ℕ := small (fun j => x j ||| y j) i

/-- The two choices of common sites, lower first and then upper. -/
@[expose]
def together (a w m j k : ℕ) : ℕ → ℕ :=
  let x := freeSites a w
  let d := Solo.weightCard m j
  let e := Solo.weightCard m (k - j)
  merge (repeatBlock (w * d) e (selection w m j (firstHalf x)))
    (selection (w * d) m (k - j) (repeatBlock w d (secondHalf x)))

/-- A fixed mask repeated across both choices. -/
@[expose]
def repeated (a w m j k : ℕ) (x : ℕ → ℕ) : ℕ → ℕ :=
  let d := Solo.weightCard m j
  let e := Solo.weightCard m (k - j)
  repeatBlock (w * d) e (repeatBlock w d (cut a w x))

variable {p o w d : ℕ}

theorem read_repeat (hp : p < w) (ho : o < d) (x : ℕ → ℕ) :
    read (repeatBlock w d x) (o * w + p) = read x p := by
  ext i
  rw [mem_read, mem_read, repeatBlock, small_eq, repeat_bit hp ho]

theorem read_first (x : ℕ → ℕ) (p : ℕ) : read (firstHalf x) p = lower (read x p) := by
  ext i
  by_cases hi : i.val < 15 <;> simp [lower, mem_read, firstHalf, hi]

theorem read_second (x : ℕ → ℕ) (p : ℕ) : read (secondHalf x) p = upper (read x p) := by
  ext i
  by_cases hi : i.val < 15 <;> simp [upper, mem_read, secondHalf, hi]
  omega

theorem read_merge (x y : ℕ → ℕ) (p : ℕ) :
    read (merge x y) p = read x p ∪ read y p := by
  ext i
  rw [mem_read, Finset.mem_union, mem_read, mem_read, merge, small_eq,
    Nat.testBit_or, Bool.or_eq_true]

end ConductorDescent.Folded
