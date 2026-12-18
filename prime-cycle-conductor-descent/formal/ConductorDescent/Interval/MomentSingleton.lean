module

public import ConductorDescent.Interval.MomentWords

/-!
# Reading the possible words from the full table

A position of multiplicity one determines an entry of
the word. Multiplicity zero contributes to neither moment.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

private noncomputable def atom (f : Nine.Three → ℕ) (c : Fin 7) : Word :=
  ((f 1, f (.ofAdd 1), f (.ofAdd 2)),
    ∑ y, digit y * (chi c * (f y : K)), ∑ y, digit y ^ 2 * (chi c * (f y : K)))

theorem vacant {f : Nine.Three → ℕ} (zero : ∑ y, f y = 0) (y : Nine.Three) :
    f y = 0 :=
  Nat.eq_zero_of_le_zero ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_univ y)).trans zero.le)

private theorem single {f : Nine.Three → ℕ} (one : ∑ y, f y = 1) (c : Fin 7) :
    atom f c = letter c (angle f) := by
  have eq (y : Nine.Three) : f y = if y = Multiplicative.ofAdd (angle f) then 1 else 0 := by
    rw [angle_one one]
    simp [← Multiplicative.toAdd.injective.eq_iff]
  simp only [atom, eq, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, mul_ite, mul_zero, mul_one,
    sum_ite_eq', mem_univ, ite_true]
  simp only [digit, toAdd_ofAdd, sq, letter]
  generalize angle f = t
  fin_cases t <;> rfl

variable {A : Grid} {D : Strip} {m : Fin 7 → ℕ} {i : Fin 7}

private theorem option (a : Frame 9 m A D) (h : m i = 1) (c : Fin 7) :
    atom (fun y => A y (join i c)) c ∈ options (decide (i = 0)) c := by
  have full := a.full (join i c)
  have coord : join i c = 0 ↔ i = 0 ∧ c = 0 :=
    (by decide : ∀ i c, join i c = 0 ↔ i = 0 ∧ c = 0) i c
  simp only [coord, grade_join, h] at full
  simp only [options, decide_eq_true_eq]
  split
  next e =>
    rw [ite_eq_left e] at full
    have z : ∑ y, A y (join i c) = 0 := by omega
    simp [atom, blank, vacant (f := fun y => A y (join i c)) z]
  next e =>
    rw [ite_eq_right e, add_zero] at full
    rw [single (f := fun y => A y (join i c)) full]
    generalize angle _ = t
    fin_cases t <;> simp

theorem singleton (a : Frame 9 m A D) (h : m i = 1) :
    (first A i, second A i) ∈ choices (decide (i = 0)) (triple D i 1) := by
  have t := summed (f := fun c => atom (fun y => A y (join i c)) c) (option a h)
  simp only [atom] at t
  simp only [first, slope, second, curve, colour, mul_sum, triple, mul_one, a.fold]
  rw [sum_comm, sum_comm (f := fun y c => digit y ^ 2 * (chi c * (A y (join i c) : K)))]
  exact t

theorem none (a : Frame 9 m A D) (h : m i = 0) :
    first A i = 0 ∧ second A i = 0 := by
  have z (c : Fin 7) : ∑ y, A y (join i c) = 0 := by
    have eq := a.full (join i c)
    rw [grade_join, h] at eq
    omega
  have zero (y : Nine.Three) (c : Fin 7) : A y (join i c) = 0 :=
    vacant (f := fun y => A y (join i c)) (z c) y
  simp [first, slope, second, curve, colour, zero]

end ConductorDescent.Interval.Moment
