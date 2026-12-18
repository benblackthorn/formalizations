module

public import ConductorDescent.Applications.OddAffine

/-!
# The fourteen unoriented lag counts

At each lag, a second walk counts the overlap modulo five.
The two orientations give the same count. Four threshold
bits encode a residue from zero to four in increasing order.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Overlap residue in the chosen sign. -/
@[expose]
def residue (S : Finset (ZMod 29)) (e : Bool) (t : ZMod 29) : ℕ :=
  let r := differenceCount S S t % 5
  if e then (5 - r) % 5 else r

/-- The smaller unoriented lag representative. -/
@[expose]
def lag (d : ℕ) : ℕ := min d (29 - d)

/-- The column belonging to a given overlap residue. -/
@[expose]
def count (d s : ℕ) : ℕ := small (fun t => small
  (walk 5 (fun i => entry i &&& entry ((i + t) % 29)) (fun _ => 1) 29) s) d

/-- A threshold for the positive sign. -/
@[expose]
def pos (d k : ℕ) : ℕ := Plane.anyBit (fun i => count d (4 - i)) (4 - k)

/-- A threshold for the negative sign. -/
@[expose]
def neg (d k : ℕ) : ℕ := Plane.anyBit (fun i => count d (1 + i)) (4 - k)

/-- A threshold using a column of signs. -/
@[expose]
def plane (d k s : ℕ) : ℕ := small (fun t => small
  (fun j => choose s (neg t j) (pos t j)) k) (lag d)

variable {i d s k : ℕ}

theorem count_bit (hi : i < width) (hd : d < 29) (hs : s < 5) :
    (count d s).testBit i = true ↔ differenceCount (sites i) (sites i) d % 5 = s := by
  rw [count, small_eq, small_eq, walk_bit hi (by simp) hs, sum_sites, Motion.overlap]
  simp only [at_site, ZMod.val_add, ZMod.val_natCast_of_lt hd, Nat.testBit_and, Bool.and_eq_true]

theorem pos_bit (hi : i < width) (hd : d < 29) :
    (pos d k).testBit i = true ↔ k < residue (sites i) false d := by
  rw [pos, Plane.anyBit_iff]
  change _ ↔ k < differenceCount (sites i) (sites i) d % 5
  constructor
  · rintro ⟨j, hj, he⟩
    rw [count_bit hi hd (by omega)] at he
    omega
  intro h
  refine ⟨4 - differenceCount (sites i) (sites i) d % 5, by omega, ?_⟩
  rw [count_bit hi hd (by omega)]
  omega

theorem neg_bit (hi : i < width) (hd : d < 29) :
    (neg d k).testBit i = true ↔ k < residue (sites i) true d := by
  rw [neg, Plane.anyBit_iff]
  change _ ↔ k < (5 - differenceCount (sites i) (sites i) d % 5) % 5
  constructor
  · rintro ⟨j, hj, he⟩
    rw [count_bit hi hd (by omega)] at he
    omega
  intro h
  refine ⟨differenceCount (sites i) (sites i) d % 5 - 1, by omega, ?_⟩
  rw [count_bit hi hd (by omega)]
  omega

theorem residue_lag (hd : d < 29) (S : Finset (ZMod 29)) (e : Bool) :
    residue S e (lag d) = residue S e d := by
  unfold lag
  rcases le_total d (29 - d) with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h, Nat.cast_sub hd.le, ZMod.natCast_self, zero_sub]
  simp only [residue, opposite_lag]

theorem plane_bit (hi : i < width) (hd : d < 29) :
    (plane d k s).testBit i = decide (k < residue (sites i) (s.testBit i) d) := by
  have h : lag d < 29 := lt_of_le_of_lt (min_le_left _ _) hd
  rw [plane, small_eq, small_eq, choose_bit hi, ← residue_lag hd]
  cases s.testBit i
  · exact Bool.eq_iff_iff.mpr ((pos_bit hi h).trans (decide_eq_true_iff.symm))
  exact Bool.eq_iff_iff.mpr ((neg_bit hi h).trans (decide_eq_true_iff.symm))

end ConductorDescent.OddCatalog
