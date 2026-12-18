module

public import ConductorDescent.Interval.GramSimple
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Even combinations and sums of simple roots

Integral combinations have even norm. The sum over a nonempty
subset has strictly positive pairing with the chosen direction, so
its norm is at least two.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

/-- The sum of all the indicated simple roots. -/
@[expose]
def mass (T : Finset (V I)) : V I := ∑ x ∈ T, x

theorem mass_insert {T : Finset (V I)} {x : V I} (hx : x ∉ T) :
    mass (insert x T) = x + mass T := sum_insert hx

theorem combine_union {S T : Finset (V I)} (dis : Disjoint S T) (c : V I → ℤ) :
    combine (S ∪ T) c = combine S c + combine T c := sum_union dis

namespace Data

variable {A : Data I} {u : V I} {S T : Finset (V I)} {x y : V I}

theorem Simple.norm (s : A.Simple u S) (hx : x ∈ S) : A.B x x = 2 := (s.1.1 x hx).1

theorem Simple.above (s : A.Simple u S) (hx : x ∈ S) : 0 < A.B u x := (s.1.1 x hx).2

theorem Simple.edge (s : A.Simple u S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    A.B x y = 0 ∨ A.B x y = -1 := s.2 x hx y hy ne

theorem Simple.even (s : A.Simple u S) (sub : T ⊆ S) (c : V I → ℤ) :
    Even (A.B (combine T c) (combine T c)) := by
  induction T using Finset.induction_on with
  | empty => simp [combine]
  | @insert z T hz ih =>
    obtain ⟨w, h⟩ := ih (Subset.trans (subset_insert _ _) sub)
    rw [show combine (insert z T) c = c z • z + combine T c from sum_insert hz,
      A.norm_add, map_smul, map_smul, LinearMap.smul_apply,
      s.norm (sub (mem_insert_self _ _)), smul_eq_mul, smul_eq_mul, h]
    exact ⟨c z * c z + w + (c z • A.B z) (combine T c), by ring⟩

theorem Simple.mass_positive (s : A.Simple u S) (sub : T ⊆ S) (ne : T.Nonempty) :
    0 < A.B u (mass T) := by
  rw [mass, map_sum]
  exact sum_pos (fun _ h => s.above (sub h)) ne

theorem Simple.lower (s : A.Simple u S) (sub : T ⊆ S) (ne : T.Nonempty) :
    2 ≤ A.B (mass T) (mass T) := by
  have z : A.B (mass T) (mass T) ≠ 0 := by
    intro h
    have p := s.mass_positive sub ne
    rw [A.symm, A.radical h, LinearMap.zero_apply] at p
    exact lt_irrefl _ p
  obtain ⟨w, eq⟩ := s.even sub (fun _ => 1)
  have e : combine T (fun _ => 1) = mass T := by simp only [combine, one_smul, mass]
  rw [e] at eq
  have pos := A.pos (mass T)
  omega

theorem mass_pair (A : Data I) (x : V I) (T : Finset (V I)) :
    A.B x (mass T) = ∑ y ∈ T, A.B x y := by rw [mass, map_sum]

theorem combine_pair (A : Data I) (x : V I) (T : Finset (V I)) (c : V I → ℤ) :
    A.B x (combine T c) = ∑ y ∈ T, c y * A.B x y := by
  simp only [combine, map_sum, map_smul, smul_eq_mul]

theorem transfer (A : Data I) {x y : V I} (eq : A.B x = A.B y) (z : V I) :
    A.B z x = A.B z y := by rw [A.symm, eq, A.symm]

theorem aligned (A : Data I) {x y z w : V I} (left : A.B x = A.B y)
    (right : A.B z = A.B w) : A.B x z = A.B y w := by rw [left, A.transfer right]

end Data

end ConductorDescent.Interval.Gram
