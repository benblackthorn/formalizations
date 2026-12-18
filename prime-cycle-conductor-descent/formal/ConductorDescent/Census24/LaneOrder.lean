module

public import ConductorDescent.Applications.NativeKeys
public import ConductorDescent.Applications.PlaneBasics

/-!
# Ordering many binary words at once

Each natural number carries one bit of every word in a block.
A selection can be made without an ambient width by toggling the
output at the selected positions where the inputs differ.
-/

public section

namespace ConductorDescent.Census24

open Finset
open scoped Classical

namespace Windows

open Nineteen.SignedKeys renaming value → number

open OddCatalog (rank rank_bound rank_high small small_eq)

/-- Parallel choice between the second and third arguments. -/
@[expose]
def select (a b c : ℕ) : ℕ := Nat.xor (Nat.land (Nat.xor b c) a) c

/-- All rows where the first of two n-bit words is larger. -/
@[expose]
def above (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => select (Nat.xor (f n) (g n)) (f n) (above f g n)

/-- Compare every row with its successor. -/
@[expose]
def rising (f : ℕ → ℕ) (n : ℕ) := above (fun j => f j >>> 1) f n

/-- Adjacent positions differing in at least one of the n bits. -/
@[expose]
def differing (f : ℕ → ℕ) (n : ℕ) :=
  Plane.anyBit (fun j => Nat.xor (f j) (f j >>> 1)) n

variable {a b c i j n : ℕ} {f g : ℕ → ℕ}

theorem select_bit :
    (select a b c).testBit i = if a.testBit i then b.testBit i else c.testBit i := by
  simp only [select, Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem above_bit :
    (above f g n).testBit i = true ↔ number g n i < number f n i := by
  unfold number
  induction n with
  | zero => simp [above, rank]
  | succ n ih =>
    have hb := rank_bound (fun j => (f j).testBit i) n
    have hc := rank_bound (fun j => (g j).testBit i) n
    rw [above, select_bit, Nat.xor_eq, Nat.testBit_xor, rank, rank]
    cases (f n).testBit i <;> cases (g n).testBit i <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false, ih, true_iff, false_iff, Nat.add_lt_add_iff_right] <;> omega

theorem rising_bit :
    (rising f n).testBit i = true ↔ number f n i < number f n (i+1) := by
  simp only [rising, above_bit, number, Nat.testBit_shiftRight, Nat.add_comm]

theorem eq_number {k : ℕ}
    (h : ∀ j < n, (f j).testBit i = (g j).testBit k) :
    number f n i = number g n k := by
  unfold number
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank, rank, h _ (Nat.lt_succ_self n), ih (fun j hj => h _ (by omega))]

theorem eq_bits {k : ℕ} (h : number f n i = number g n k) (hj : j < n) :
    (f j).testBit i = (g j).testBit k := by
  unfold number at h
  induction n with
  | zero => omega
  | succ n ih =>
    have hb := rank_bound (fun j => (f j).testBit i) n
    have hc := rank_bound (fun j => (g j).testBit k) n
    rw [rank, rank] at h
    have he : (f n).testBit i = (g n).testBit k := by
      split at h <;> split at h <;> first | omega | simp_all
    rw [he, Nat.add_right_cancel_iff] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
    · exact ih h h'
    exact he

theorem differing_ne (h : (differing f n).testBit i = true) :
    number f n i ≠ number f n (i+1) := by
  intro e
  obtain ⟨u,hu,ht⟩ := Plane.anyBit_iff.mp h
  rw [Nat.xor_eq, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.add_comm 1, eq_bits e hu, Bool.xor_self] at ht
  contradiction

end Windows

end ConductorDescent.Census24
