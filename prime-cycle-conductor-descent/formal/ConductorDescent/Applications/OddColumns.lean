module

public import ConductorDescent.Applications.OddProposal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Reading the proposed masks in parallel

A column is a set of candidate indices. Boolean operations test
the same question at every index. The walk accumulates weighted
counts modulo a small integer.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Number of candidate indices. -/
@[expose]
def width : ℕ := 132933

/-- All candidate indices. -/
@[expose]
def space : ℕ := 2 ^ width - 1

/-- Complement within the indicated width. -/
@[expose]
def flip (m : ℕ) : ℕ := space ^^^ m

/-- Select one of two bits at each index. -/
@[expose]
def choose (a b c : ℕ) : ℕ := (a &&& b) ||| (flip a &&& c)

/-- Reduce small arguments to shared numerals before the next recursive call. -/
@[expose]
def small {α : Type} (f : ℕ → α) (i : ℕ) : α :=
  match i with
  | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5
  | 6 => f 6 | 7 => f 7 | 8 => f 8 | 9 => f 9 | 10 => f 10 | 11 => f 11
  | 12 => f 12 | 13 => f 13 | 14 => f 14 | 15 => f 15 | 16 => f 16 | 17 => f 17
  | 18 => f 18 | 19 => f 19 | 20 => f 20 | 21 => f 21 | 22 => f 22 | 23 => f 23
  | 24 => f 24 | 25 => f 25 | 26 => f 26 | 27 => f 27 | 28 => f 28 | 29 => f 29
  | _ => f i

/-- Sites zero through twenty-eight, followed by the key sign. -/
@[expose]
def entry (j : ℕ) : ℕ := small (fun i => ColumnBank.column proposal i &&& space) j

/-- For weights at most m and s < m, candidates whose first n columns have
weighted sum s modulo m. -/
@[expose]
def walk (m : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then space else 0
  | n + 1, s => choose (f n)
      (small (walk m f g n) ((s + m - g n) % m)) (walk m f g n s)

theorem small_eq {α : Type} (f : ℕ → α) (i : ℕ) : small f i = f i := by
  unfold small
  split <;> rfl

variable {i n a b c : ℕ}

theorem space_bit (hi : i < width) : space.testBit i = true := by
  have he (m : ℕ) (h : i < m) : Nat.testBit (2 ^ m - 1) i = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true h]
  exact he width hi

theorem flip_bit (hi : i < width) : (flip a).testBit i = !(a.testBit i) := by
  rw [flip, Nat.testBit_xor, space_bit hi]
  cases a.testBit i <;> rfl

theorem choose_bit (hi : i < width) :
    (choose a b c).testBit i = if a.testBit i then b.testBit i else c.testBit i := by
  rw [choose, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, flip_bit hi]
  cases a.testBit i <;> simp

private theorem previous {m s x : ℕ} (hs : s < m) (hx : x ≤ m) (a : ℕ) :
    a % m = (s + m - x) % m ↔ (a + x) % m = s := by
  have hm : s + m - x + x = s + m := Nat.sub_add_cancel (by omega)
  have he : (a + x) % m = (s + m - x + x) % m ↔ (a + x) % m = s := by
    rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  rw [← he]
  exact ⟨fun h => Nat.ModEq.add_right x h, fun h => Nat.ModEq.add_right_cancel' x h⟩

theorem walk_bit {m : ℕ} {f g : ℕ → ℕ} (hi : i < width) (hg : ∀ j < n, g j ≤ m)
    {s : ℕ} (hs : s < m) :
    (walk m f g n s).testBit i = true ↔
      (∑ j ∈ Finset.range n, if (f j).testBit i then g j else 0) % m = s := by
  induction n generalizing s with
  | zero =>
    rw [walk, Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
    split
    · next h => simp [h, space_bit hi]
    next h => simp [Ne.symm h]
  | succ n ih =>
    have hg' : ∀ j < n, g j ≤ m := fun j hj => hg j (by omega)
    rw [walk, choose_bit hi, Finset.sum_range_succ, small_eq]
    cases (f n).testBit i with
    | true =>
      simp only [ite_true]
      rw [ih hg' (Nat.mod_lt _ (by omega)), previous hs (hg n (by omega))]
    | false => simpa using ih hg' hs

end ConductorDescent.OddCatalog
