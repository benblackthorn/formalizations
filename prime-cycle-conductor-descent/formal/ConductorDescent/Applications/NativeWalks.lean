module

public import ConductorDescent.Applications.NativeEdges
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cardinality and moment checks on the digit columns

Unit weights modulo twenty recover sizes exactly. Weights indexed
by time, or its square, recover the corresponding sums in the
field of nineteen elements.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

/-- Joint indicator of digits one and four. -/
@[expose]
def group (b : Bank) (i : ℕ) := color b 1 i ||| color b 4 i

/-- Rows with the required size at digit d. -/
@[expose]
def sizeMask (b : Bank) (d : ℕ) :=
  walk 20 (color b d) (fun _ => 1) 19 (if d == 0 then 3 else 4)

/-- Rows with the given sum of sites. -/
@[expose]
def sumMask (f : ℕ → ℕ) (s : ℕ) := small (walk 19 f id 19) s

/-- Rows with the given sum of squared sites. -/
@[expose]
def squareMask (f : ℕ → ℕ) (s : ℕ) := small (walk 19 f (fun i => (i*i)%19) 19) s

variable {b : Bank} {i d s : ℕ}

theorem at_site (h : Valid b i) (hd : d < 5) (x : ZMod 19) :
    (color b d x.val).testBit i = true ↔ row b i x = (d : ZMod 5) := by
  rw [color_bit h hd (ZMod.val_lt x), ZMod.natCast_zmod_val]

theorem size_ok (h : Valid b i) (hd : d < 5) (hs : (sizeMask b d).testBit i = true) :
    (sites (row b i) d).card = if d == 0 then 3 else 4 := by
  have hn : (if d == 0 then 3 else 4 : ℕ) < 20 := by split <;> decide
  rw [sizeMask, walk_bit h.1 (by simp) hn, sum_nineteen] at hs
  simp only [at_site h hd] at hs
  have he : (sites (row b i) d).card % 20 = if d == 0 then 3 else 4 := by
    rwa [sites, Finset.card_filter]
  have hb : (sites (row b i) d).card ≤ 19 := by
    simpa only [ZMod.card] using (sites (row b i) d).card_le_univ
  rwa [Nat.mod_eq_of_lt (by omega)] at he

private theorem walk_sum {f g : ℕ → ℕ} (hi : i < width) (hs : s < 19)
    (hg : ∀ j < 19, g j ≤ 19) (ht : (walk 19 f g 19 s).testBit i = true) :
    ∑ x : ZMod 19, (if (f x.val).testBit i then (g x.val : ZMod 19) else 0) = ↑s := by
  rw [walk_bit hi hg hs, sum_nineteen] at ht
  have he := congrArg (Nat.cast : ℕ → ZMod 19) ht
  simpa only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using he

theorem centre_eq (h : Valid b i) (hd : d < 5) (hs : s < 19)
    (ht : (sumMask (color b d) s).testBit i = true) :
    centre (row b i) d = ↑s := by
  rw [sumMask, small_eq] at ht
  have he := walk_sum h.1 hs (g := id) (fun _ hj => hj.le) ht
  rw [centre, sites, Finset.sum_filter]
  simpa only [at_site h hd, id_eq, ZMod.natCast_zmod_val] using he

theorem squares_eq {f : ℕ → ℕ} (hi : i < width) (hs : s < 19)
    (ht : (squareMask f s).testBit i = true) :
    ∑ x : ZMod 19, (if (f x.val).testBit i then x^2 else 0) = ↑s := by
  rw [squareMask, small_eq] at ht
  have he := walk_sum hi hs (g := fun j => (j*j)%19) (by intros; omega) ht
  simpa only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, sq] using he

theorem zero_squares (h : Valid b i) (hs : s < 19)
    (ht : (squareMask (color b 0) s).testBit i = true) : squares (row b i) 0 = ↑s := by
  rw [squares, sites, Finset.sum_filter]
  simpa only [at_site h (by decide : 0 < 5), Nat.cast_zero] using squares_eq h.1 hs ht

theorem group_squares (h : Valid b i) (hs : s < 19)
    (ht : (squareMask (group b) s).testBit i = true) :
    squares (row b i) 1 + squares (row b i) 4 = ↑s := by
  rw [← squares_eq h.1 hs ht, squares, squares, sites, sites, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [group, Nat.testBit_or, Bool.or_eq_true, at_site h (by decide : 1 < 5),
    at_site h (by decide : 4 < 5), Nat.cast_one, Nat.cast_ofNat]
  by_cases hx : row b i x = 1
  · simp [hx, show (1 : ZMod 5) ≠ 4 by decide]
  simp [hx]

end ConductorDescent.Nineteen.Columns
