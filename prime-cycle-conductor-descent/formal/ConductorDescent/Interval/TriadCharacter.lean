module

public import ConductorDescent.Interval.TriadRing
public import Mathlib.Algebra.CharP.Lemmas

/-!
# A colour character and its conjugation

Use a seventh root of unity in the field of 729 elements, with
conjugation given by the twenty-seventh power. The time coordinate
takes values in the prime field.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v

open Finset

/-- The colour character. -/
@[expose]
def chi (i : Fin 7) : K := power (104 * i.val)

/-- Embed a time digit in the prime field. -/
@[expose]
def time (i : Fin 3) : K :=
  if i = 0 then 0 else if i = 1 then 1 else power 364

/-- The involution reversing the colour character. -/
@[expose]
noncomputable def bar : K →+* K := iterateFrobenius K 3 3

theorem chi_zero : chi 0 = 1 := by decide +kernel

theorem chi_add (i j : Fin 7) : chi (i+j) = chi i * chi j :=
  (by decide +kernel : ∀ i j, chi (i+j) = chi i * chi j) i j

theorem chi_bar (i : Fin 7) : bar (chi i) = chi (-i) :=
  (by decide +kernel : ∀ i, bar (chi i) = chi (-i)) i

theorem chi_sub (i j : Fin 7) : chi (i-j) = chi i * bar (chi j) := by
  rw [sub_eq_add_neg, chi_add, chi_bar]

theorem chi_sum : ∑ i, chi i = 0 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  decide +kernel

theorem time_zero : time 0 = 0 := by decide +kernel
theorem time_sub (i j : Fin 3) : time (i-j) = time i - time j :=
  (by decide +kernel : ∀ i j, time (i-j) = time i - time j) i j

theorem time_bar (i : Fin 3) : bar (time i) = time i :=
  (by decide +kernel : ∀ i, bar (time i) = time i) i

theorem minus_two : -(2 : K) = 1 := by decide +kernel

end ConductorDescent.Interval.Triad
