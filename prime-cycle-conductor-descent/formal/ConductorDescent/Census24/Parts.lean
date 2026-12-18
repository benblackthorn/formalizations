module

public import ConductorDescent.Census24.Places
public import ConductorDescent.Census24.Blocks

/-!
# Contributions of the three blocks

A choice in one parent column fixes a pair of child columns.
Their places can be added before consulting the other blocks.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- A short sum of natural numbers. -/
@[expose]
def series (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (series f n) (f n)

/-- Both child columns over a single parent column. -/
@[expose]
def twoPlaces (r : ℕ) (a : Frame) (neg : Bool) (j x : ℕ) : ℕ :=
  Nat.add (place (2*r) neg j x) (place (2*r) neg (r+j) (Nat.sub (a j) x))

/-- Contribution of a block starting at j with local address i. -/
@[expose]
def part (r : ℕ) (a : Frame) (neg : Bool) (j i : ℕ) : ℕ :=
  series (fun u => twoPlaces r a neg (j+u) (pick (splits r a) j i u)) (r/3)

theorem series_eq (f : ℕ → ℕ) (n : ℕ) : series f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, Nat.add_eq, ih, sum_range_succ]

theorem place_extend (r : ℕ) (a f : Frame) (neg : Bool) :
    ∑ j ∈ range (2*r), place (2*r) neg j (extend r a f j) =
      ∑ j ∈ range r, twoPlaces r a neg j (f j) := by
  rw [show range (2*r) = range (r+r) by rw [two_mul], sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have ht := mem_range.mp hj
  simp only [extend, ht, ite_true, ite_eq_right (by omega : ¬r+j < r),
    Nat.add_sub_cancel_left, twoPlaces, Nat.add_eq, Nat.sub_eq]

theorem sum_chain (k : ℕ) (x y z : Frame) (f : ℕ → ℕ → ℕ) :
    ∑ j ∈ range (3*k), f j (chain k x y z j) =
      (∑ j ∈ range k, f (0+j) (x j)) + (∑ j ∈ range k, f (k+j) (y j)) +
        ∑ j ∈ range k, f (2*k+j) (z j) := by
  rw [show range (3*k) = range (2*k+k) by congr 1; omega, sum_range_add]
  conv_lhs =>
    arg 1
    rw [show range (2*k) = range (k+k) by rw [two_mul], sum_range_add]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have ht := mem_range.mp hj
  simp only [chain, ht, ite_true, Nat.zero_add, ite_eq_right (by omega : ¬k+j < k),
    ite_eq_left (by omega : k+j < 2*k), ite_eq_right (by omega : ¬2*k+j < k),
    ite_eq_right (by omega : ¬2*k+j < 2*k), Nat.add_sub_cancel_left]

theorem transform_parts {r i : ℕ} {a : Frame} {w : Word} (hr : Step r)
    (hw : Balanced w) (ha : Reads (2*r) w (child r a i)) (neg : Bool) :
    let k := r/3
    let x := extent (splits r a) 0 k
    let y := extent (splits r a) k k
    part r a neg 0 (i%x) + part r a neg k (i/x%y) + part r a neg (2*k) (i/x/y) =
      transform (2*r) neg w := by
  have hp := hr.pos
  dsimp only
  rw [← ha.transform_eq hw hr.double (by omega), child, place_extend]
  conv_rhs =>
    arg 1
    rw [← hr.triple]
  simp only [part, series_eq, low, sum_chain]

end ConductorDescent.Census24
