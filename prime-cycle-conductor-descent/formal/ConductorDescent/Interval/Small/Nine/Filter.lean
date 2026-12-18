module

public import ConductorDescent.Interval.Small.Nine.Middle

/-!
# What matching opposite scores imply
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

theorem matched {l : ℕ → ℕ} {u v x y : ℕ} {a b : Bool}
    (e : (u : ℤ) - v = -((x : ℤ) - y))
    (ha : accept l u v a = true) (hb : accept l x y b = true) :
    a = true ∧ b = true := by
  have key : (if u < v then v-u else u-v) = (if x < y then y-x else x-y) := by
    split_ifs <;> omega
  simp only [accept, key] at ha hb
  generalize l (if x < y then y-x else x-y) = c at ha hb
  split at ha <;> rename_i h
  · rw [ite_eq_left h] at hb
    exact ⟨ha, hb⟩
  rw [ite_eq_right h] at hb
  split at ha <;> rename_i t
  · rw [ite_eq_left t] at hb
    simp only [decide_eq_true_eq] at ha hb
    omega
  rw [ite_eq_right t] at hb
  simp only [decide_eq_true_eq] at ha hb
  omega

theorem mask_mem {a b c : List ℕ} (h : (a,b,c) ∈ trios) :
    (mask a b c, a ++ b ++ c) ∈ masks := List.mem_map.mpr ⟨(a,b,c), h, rfl⟩

theorem panel_mem {b m d : ℕ} (hb : b < 8) (hm : m < 2) (hd : d < 3) :
    panel b m d ∈ shifts := by
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, ?_⟩
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

/-- Data selected by a particular labelling of a row. -/
structure Drawing (m : ℕ) where
  /-- Index of the chosen list of nine exponents. -/
  n : ℕ
  /-- Occurrence numbers in the first fibre, beginning with zero. -/
  low : List ℕ
  /-- Occurrence numbers in the second fibre of the partition. -/
  mid : List ℕ
  /-- Occurrence numbers in the third fibre of the partition. -/
  high : List ℕ
  /-- Three bits recording the orientations within the fibres. -/
  b : ℕ
  /-- Increment from the second fibre to the third after normalizing the first increment. -/
  d : ℕ
  numbered : n < 887
  bins : (low,mid,high) ∈ trios
  first : Within low
  second : Within mid
  third : Within high
  panelled : panel b m d ∈ shifts

namespace Drawing

variable {m : ℕ}

/-- Read the chosen exponent list in the order of the three fibres. -/
@[expose]
def ordered (x : Drawing m) (i : ℕ) : ℕ :=
  word x.n (atSite (x.low ++ x.mid ++ x.high) i)

/-- Corrected score for the directed quotient step through the three fibres. -/
@[expose]
def coarse (x : Drawing m) := across (word x.n) x.low x.mid x.high

/-- Median of the three combined scores for the possible lifts. -/
@[expose]
def fine (x : Drawing m) := liftMedian x.ordered x.b m x.d

/-- Quotient sum in packed arithmetic, with three corrections and the common offsets. -/
@[expose]
def firstSum (x : Drawing m) :=
  dot (matrix (word x.n)) (mask x.low x.mid x.high) + 3 * digit 0

theorem offset (x : Drawing m) : (x.firstSum : ℤ) - 30 * 1073741824 = x.coarse :=
  quotient_read _ x.first x.second x.third

theorem test (x : Drawing m) (h : checkWord x.n = true) :
    accept label1 x.firstSum (30 * 1073741824)
      (shifts.all (liftTest x.n x.firstSum (matrix x.ordered))) = true := by
  unfold checkWord at h
  have ok := List.all_eq_true.mp h _ (mask_mem x.bins)
  simp only [quotientTest] at ok
  unfold firstSum ordered
  exact ok

end Drawing

end ConductorDescent.Interval.Small.NineSites
