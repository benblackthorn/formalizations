module

public import ConductorDescent.Interval.ThirdStrip
public import ConductorDescent.Interval.DigitsOrigins

/-!
# Generating the three-fibre rows

The three totals of the first columns and the capacity nine
determine a short list. The remaining column is obtained by
subtraction.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Ordered partitions of a grade population among three fibres. -/
@[expose]
def parts (n : ℕ) : List Nine.Triple :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n+1-i)).map fun j => (i, j, n-i-j)

/-- Population after removing the mark. -/
@[expose]
def size (p : Digits.Triple) (i : Fin 7) : ℕ :=
  counts p 1 i * 7 - if i = 0 then 1 else 0

/-- First component is a minimum. -/
@[expose]
def begins (x : Nine.Triple) : Bool := decide (x.1 ≤ x.2.1 ∧ x.1 ≤ x.2.2)

/-- All populations in one column agree. -/
@[expose]
def flat (x : Nine.Triple) : Bool := decide (x.1 = x.2.1 ∧ x.1 = x.2.2)

/-- The three assigned columns leave nonnegative space for the last. -/
@[expose]
def fits (a b c : Nine.Triple) : Bool :=
  decide (a.1 + b.1 + c.1 ≤ 9 ∧ a.2.1 + b.2.1 + c.2.1 ≤ 9 ∧ a.2.2 + b.2.2 + c.2.2 ≤ 9)

/-- Complete the row using the remaining capacities. -/
@[expose]
def fill (a b c : Nine.Triple) : Row :=
  (a, b, c, 9-(a.1 + b.1 + c.1), 9-(a.2.1 + b.2.1 + c.2.1), 9-(a.2.2 + b.2.2 + c.2.2))

/-- Generate rows whose first column starts at a minimum. If `tie` holds and
that column is constant, require a minimum first in the third column too. -/
@[expose]
def rows (i j k : ℕ) (tie : Bool) : List Row :=
  ((parts i).filter begins).flatMap fun a =>
    ((parts k).filter fun c => !(tie && flat a) || begins c).flatMap fun c =>
      ((parts j).filter fun b => fits a b c).map fun b => fill a b c

/-- Rows for the three unmarked grades after choosing fibre origins. -/
@[expose]
def options (p : Digits.Triple) : List Row :=
  rows (size p 0) (size p (layout p).1) (size p (layout p).2.1)
    (decide (p.2.1 = (layout p).2.1))

private theorem part_mem {x y z n : ℕ} (sum : x + y + z = n) : (x, y, z) ∈ parts n := by
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega),
    by rw [show n - x - y = z by omega]⟩

variable {p : Digits.Triple} {A : Grid} {D : Strip}

private theorem marked (f : Begins D p.2.1) :
    (!(decide (p.2.1 = (layout p).2.1) && flat (triple D 0 1)) ||
      begins (triple D (layout p).2.1 1)) = true := by
  by_cases q : (decide (p.2.1 = (layout p).2.1) && flat (triple D 0 1)) = true
  · rw [q, Bool.not_true, Bool.false_or]
    simp only [Bool.and_eq_true, flat, decide_eq_true_eq, triple, mul_one] at q
    have all (y : Nine.Three) : D y 0 = D 1 0 := by
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
      fin_cases z
      · rfl
      · exact q.2.1.symm
      exact q.2.2.symm
    simp only [begins, triple, mul_one, decide_eq_true_eq, ← q.1]
    exact ⟨f.2 all _, f.2 all _⟩
  simp [Bool.eq_false_iff.mpr q]

theorem read_mem (a : Frame 9 (counts p 1) A D) (v : Valid p) (f : Begins D p.2.1) :
    read D p ∈ options p := by
  let t (i) := triple D i 1
  have ok (i) : t i ∈ parts (size p i) := by
    apply part_mem
    have h := a.totals i
    rw [Nine.three_sum] at h
    simp only [mul_one, size]
    omega
  refine List.mem_flatMap.mpr ⟨t 0, List.mem_filter.mpr ⟨ok _, ?_⟩, ?_⟩
  · exact decide_eq_true ⟨f.1 _, f.1 _⟩
  refine List.mem_flatMap.mpr ⟨t (layout p).2.1, List.mem_filter.mpr ⟨ok _, marked f⟩, ?_⟩
  have h := four a v 1
  have j := four a v (Multiplicative.ofAdd 1)
  have k := four a v (Multiplicative.ofAdd 2)
  refine List.mem_map.mpr ⟨t (layout p).1, List.mem_filter.mpr ⟨ok _, ?_⟩, ?_⟩
  · simp only [fits, t, triple, mul_one, decide_eq_true_eq]
    omega
  simp only [read, fill, t, triple, mul_one, Prod.mk.injEq, true_and]
  omega

end ConductorDescent.Interval.Third
