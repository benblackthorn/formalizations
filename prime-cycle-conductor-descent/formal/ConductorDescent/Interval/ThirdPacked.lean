module

public import ConductorDescent.Interval.ThirdStrip
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Cyclic convolution in base 256

Convolve by multiplying base-256 integers modulo the
seventh power of the base minus one. Each coefficient is
at most 243, so there can be no carry between columns.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Weight of a grade in a packed row. -/
@[expose]
def unit (d : Fin 7) : ℕ := 256 ^ d.val

/-- The cyclic modulus for seven base-256 digits. -/
@[expose]
def modulus : ℕ := 256^7 - 1

/-- Weighted row of populations. -/
@[expose]
def pack (f : Fin 7 → ℕ) : ℕ := ∑ i, f i * unit i

private theorem multiply (f g : Fin 7 → ℕ) :
    pack f * pack (fun i => g (-i)) ≡
      pack (fun d => ∑ i, f i * g (i - d)) [MOD modulus] := by
  simp only [pack, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun d i => f i * g (i - d) * unit d)]
  conv_lhs => rw [sum_comm]
  refine Nat.ModEq.sum fun i _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.subRight i)]
  refine Nat.ModEq.sum fun d _ => ?_
  simp only [Equiv.subRight_apply, neg_sub]
  rw [mul_mul_mul_comm]
  apply Nat.ModEq.mul_left
  exact (by decide +kernel : ∀ i d : Fin 7, unit i * unit (d-i) ≡ unit d [MOD modulus]) i d

private theorem reverse_pack (g : Fin 7 → ℕ) :
    pack (fun i => g (-i)) = ∑ i, g i * unit (-i) := by
  rw [pack, ← Equiv.sum_comp (Equiv.neg (Fin 7))]
  simp

theorem converge (D : Strip) (h : Nine.Three) :
    (∑ y, pack (D y) * ∑ i, D (y * h) i * unit (-i)) ≡ pack (mass D h) [MOD modulus] := by
  have all := Nat.ModEq.sum (s := univ) fun y _ => multiply (D y) (D (y * h))
  simp only [reverse_pack] at all
  apply all.trans
  rw [Nat.ModEq]
  apply congrArg (· % modulus)
  simp only [pack, mass, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {A : Grid} {D : Strip} {p : Digits.Triple}

theorem bounded (a : Frame 9 (counts p 1) A D) (h : Nine.Three) (d : Fin 7) :
    mass D h d ≤ 243 := by
  have bound (y : Nine.Three) (j : Fin 7) : D y j ≤ 9 :=
    (single_le_sum (s := univ) (f := D y) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (a.size y).le
  have row (y : Nine.Three) : (∑ i, D y i * D (y * h) (i-d)) ≤ 81 := by
    refine le_trans (sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (bound (y*h) (i-d)))) ?_
    rw [← sum_mul, a.size y]
    decide
  rw [mass, sum_comm, Nine.three_sum]
  exact Nat.add_le_add (Nat.add_le_add (row _) (row _)) (row _)

end ConductorDescent.Interval.Third
