module

public import ConductorDescent.Interval.Small.Nine.Fibre
public import ConductorDescent.Interval.Small.Nine.Test

/-!
# Cyclically invariant scores
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- Middle of the three signed scores, retaining multiplicities. -/
@[expose]
def middle (a b c : ℤ) := a+b+c - min a (min b c) - max a (max b c)

theorem median_cast (a b c : ℕ) :
    (median a b c : ℤ) = middle a b c := by
  unfold median middle
  omega

theorem middle_rot (a b c : ℤ) : middle a b c = middle b c a := by
  unfold middle
  omega

theorem middle_neg (a b c : ℤ) : middle (-a) (-b) (-c) = -middle a b c := by
  unfold middle
  omega

theorem middle_add (a b c x : ℤ) : middle (a+x) (b+x) (c+x) = middle a b c + x := by
  unfold middle
  omega

/-- Median of the combined scores for the three lateral shifts. -/
@[expose]
def liftMedian (f : ℕ → ℕ) (b m d : ℕ) : ℤ :=
  middle (combined f b m d 0) (combined f b m d 1) (combined f b m d 2)

theorem center_read (f : ℕ → ℕ) (b m d : ℕ) :
    (center (matrix f) (panel b m d) : ℤ) =
      liftMedian f b m d - 1123 * probeWeight 0 + 10107 * 1073741824 := by
  simp only [center, panel, median_cast, lift_read, sub_eq_add_neg, add_assoc, middle_add,
    liftMedian]

theorem second_read (f : ℕ → ℕ) (b m d u : ℕ) :
    (((center (matrix f) (panel b m d) + 1123 * digit 0 + u) * (m+1) : ℕ) : ℤ) -
        ((11260 * 1073741824 * (m+1) : ℕ) : ℤ) =
      ((u-30 * 1073741824 : ℤ) + liftMedian f b m d) * (m+1) := by
  push_cast
  rw [center_read, probeWeight]
  ring

end ConductorDescent.Interval.Small.NineSites
