module

public import ConductorDescent.Interval.DigitsInputs
import ConductorDescent.Interval.DigitsWeight
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Telescoping modulo forty-nine

The weighted congruence uses the original exponents, even though
its conclusion depends only on their first digits.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G]

private theorem telescoping (a : G → Fin 49) (t : G) :
    (∑ x, (diff a t x).val) ≡ 0 [MOD 49] := by
  have step (x : G) : (diff a t x).val + (a (x * t)).val ≡ (a x).val [MOD 49] := by
    rw [Nat.ModEq, ← Fin.val_add, diff, sub_add_cancel, Nat.mod_eq_of_lt (a x).isLt]
  have h := Nat.ModEq.sum (s := univ) fun x _ => step x
  have eq : (∑ x, (a (x * t)).val) = ∑ x, (a x).val :=
    Equiv.sum_comp (Equiv.mulRight t) (fun x => (a x).val)
  rw [sum_add_distrib, eq] at h
  apply Nat.ModEq.add_right_cancel' (∑ x, (a x).val)
  rwa [zero_add]

/-- The total grade of a row's ordered differences at one lag. -/
@[expose]
def weight (a : G → Fin 49) (t : G) : ℕ :=
  ∑ x, (grade (diff a t x)).val

theorem Admissible.weighted {a b : G → Fin 49} (h : Admissible a b) (t : G) :
    weight a t + weight b t ≡ 0 [MOD 49] := by
  by_cases e : t = 1
  · simp [e, weight, Nat.ModEq, diff, show grade 0 = 0 from rfl]
  obtain ⟨_, u⟩ := h.2.2 t e
  have s := u.weights
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
    Fintype.sum_option, Fintype.sum_option] at s
  have add := (telescoping a t).add (telescoping b t)
  rw [zero_add] at add
  apply Nat.ModEq.trans _ add
  simpa only [pooled, adjoin, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    show grade 0 = 0 from rfl, Fin.val_zero, zero_add, weight] using s.symm

end ConductorDescent.Interval.Digits
