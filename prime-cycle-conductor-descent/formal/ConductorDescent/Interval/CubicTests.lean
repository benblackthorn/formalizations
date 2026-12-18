module

public import ConductorDescent.Interval.CubicTiles
public import ConductorDescent.Interval.CubicCover

/-!
# All sums of three generators as one family of columns

The index of a test is written in base 23. Its digits
specify the three generators to be added. The three
block patterns give their coordinate functions.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine

/-- Index of a test, in order of increasing first digit. -/
def index (i j k : Fin 23) : ℕ := k.val*529 + (j.val*23 + i.val)

/-- Columns of the test vectors. -/
@[expose]
def tests (u : Fin 22) : Pack :=
  Pack.mk (tile 529 (tile 23 (2^u.val) 23) 23) 0 +
  Pack.mk (tile 529 (bar 23 u.val) 23) 0 +
  Pack.mk (bar 529 u.val) 0

private theorem low (i j k : Fin 23) (u : Fin 22) :
    (tile 529 (tile 23 (2^u.val) 23) 23).testBit (index i j k) =
      decide (u.val = i.val) := by
  have b : Fits 23 (2^u.val) := by
    intro t h
    simp [show u.val ≠ t by omega]
  have outer : Fits 529 (tile 23 (2^u.val) 23) := b.repeat 23
  rw [index,outer.bit _ _ _ k.isLt (by omega),b.bit _ _ _ j.isLt i.isLt,
    Nat.testBit_two_pow]

private theorem middle (i j k : Fin 23) (u : Fin 22) :
    (tile 529 (bar 23 u.val) 23).testBit (index i j k) = decide (u.val = j.val) := by
  have b : Fits 529 (bar 23 u.val) := bar_fits 23 u.val 23 (by omega)
  rw [index,b.bit _ _ _ k.isLt (by omega),bar_at _ _ _ _ i.isLt]

private theorem high (i j k : Fin 23) (u : Fin 22) :
    (bar 529 u.val).testBit (index i j k) = decide (u.val = k.val) := by
  rw [index,bar_at _ _ _ _ (by omega)]

theorem tests_read (i j k : Fin 23) :
    (fun u => Pack.read (index i j k) (tests u)) = basis i + basis j + basis k := by
  ext u
  rw [tests,Pack.read_add,Pack.read_add]
  simp [Pack.read,low,middle,high,basis]

theorem Degree.test {f : Params → F} (d : Degree 3 f)
    (h : ∀ m, f (fun u => Pack.read m (tests u)) = 0) : ∀ x, f x = 0 := by
  apply d.vanish
  intro k j i
  have eq := h (index i j k)
  rw [tests_read] at eq
  simpa only [Cover,zero_add] using eq

end ConductorDescent.Interval.Cubic
