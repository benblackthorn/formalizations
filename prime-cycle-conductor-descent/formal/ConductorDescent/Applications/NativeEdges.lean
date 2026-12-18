module

public import ConductorDescent.Applications.NativeColumns
public import ConductorDescent.Applications.NativeCounter

/-!
# Columns of the lag histogram

At each initial position test the five possible starting digits.
The three low bits of the number of successes give the residue of
the histogram bin modulo eight.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

/-- Sites whose digit increases by d at lag t. -/
@[expose]
def edges (b : Bank) (d t i : ℕ) : ℕ :=
  let j := (i+t)%19
  let f := fun k => color b k i &&& color b ((k+d)%5) j
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4

/-- The j-th low bit of a histogram bin. -/
@[expose]
def read (b : Bank) (d t j : ℕ) :=
  small (fun a => small (fun s => small (count3 (edges b a s) 19) j) t) d

theorem sum_nineteen {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j ∈ Finset.range 19, f j = ∑ j : ZMod 19, f j.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (ZMod.finEquiv 19).toEquiv.sum_comp (fun j => f j.val)

private theorem transition : ∀ x y d : ZMod 5,
    ((((x = 0 ∧ y = 0+d) ∨ (x = 1 ∧ y = 1+d)) ∨ (x = 2 ∧ y = 2+d)) ∨
      (x = 3 ∧ y = 3+d)) ∨ (x = 4 ∧ y = 4+d) ↔ y-x = d := by decide +kernel

variable {b : Bank} {i j : ℕ}

theorem edge_bit (h : Valid b i) (d t : ℕ) (hj : j < 19) :
    (edges b d t j).testBit i = true ↔ row b i (↑j+↑t) - row b i j = (d : ZMod 5) := by
  have he (k : ℕ) (hk : k < 5) :
      (color b k j &&& color b ((k+d)%5) ((j+t)%19)).testBit i = true ↔
        row b i j = (k : ZMod 5) ∧ row b i (↑j+↑t) = ↑k+↑d := by
    rw [Nat.testBit_and, Bool.and_eq_true, color_bit h hk hj,
      color_bit h (by omega) (by omega), ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_add]
  simp only [edges, Nat.testBit_or, Bool.or_eq_true, he 0 (by decide), he 1 (by decide),
    he 2 (by decide), he 3 (by decide), he 4 (by decide), Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  exact transition _ _ _

theorem read_bit (h : Valid b i) (d t : ℕ) (hj : j < 3) :
    (read b d t j).testBit i = (hist (row b i) t d).testBit j := by
  rw [read, small_eq, small_eq, small_eq, counter_bit _ _ _ hj, sum_nineteen, hist]
  have he (x : ZMod 19) := edge_bit h d t (ZMod.val_lt x)
  simp only [ZMod.natCast_zmod_val] at he
  simp only [he]

end ConductorDescent.Nineteen.Columns
