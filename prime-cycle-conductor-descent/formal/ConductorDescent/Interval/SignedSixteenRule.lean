module

import ConductorDescent.Interval.FiveColumns
public import ConductorDescent.Interval.SignedSixteenMajor
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two heptagons have opposite fifth labels

Each row telescopes at every lag, so a contribution at label
zero from one heptagon forces the same for the other.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Digits Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 5}

private theorem choices (u v w x y : ℕ) (size : u+v+w+x+y = 32)
    (hu : u%7 = 2) (hv : v%7 = 4) (hw : w%7 = 4) (hx : x%7 = 4) (hy : y%7 = 4)
    (zero : u • (0 : Fin 5) + v • (1 : Fin 5) + w • (2 : Fin 5) + x • (3 : Fin 5) +
      y • (4 : Fin 5) = 0) : u = 16 ∨ u = 2 ∧ (v = 11 ∨ w = 11) := by
  have test : ∀ u v w x y : Fin 3, u.val+v.val+w.val+x.val+y.val = 2 →
      (2+7*u.val) • (0 : Fin 5) + (4+7*v.val) • (1 : Fin 5) + (4+7*w.val) • (2 : Fin 5) +
        (4+7*x.val) • (3 : Fin 5) + (4+7*y.val) • (4 : Fin 5) = 0 →
      2+7*u.val = 16 ∨ 2+7*u.val = 2 ∧ (4+7*v.val = 11 ∨ 4+7*w.val = 11) := by
    decide +kernel
  rw [show u = 2+7*(u/7) by omega,show v = 4+7*(v/7) by omega,
    show w = 4+7*(w/7) by omega] at zero ⊢
  rw [show x = 4+7*(x/7) by omega,show y = 4+7*(y/7) by omega] at zero
  exact test ⟨u/7,by omega⟩ ⟨v/7,by omega⟩ ⟨w/7,by omega⟩ ⟨x/7,by omega⟩
    ⟨y/7,by omega⟩ (by exact (show u/7+v/7+w/7+x/7+y/7 = 2 by omega)) zero

theorem FifthRule.options (h : FifthRule a b) (n : Fintype.card G = 16) (t : G)
    (ne : t ≠ 1) : column a t 0 + column b t 0 = 16 ∨
      column a t 0 + column b t 0 = 2 ∧
        (column a t 1 + column b t 1 = 11 ∨ column a t 2 + column b t 2 = 11) := by
  let f := fun i => column a t i + column b t i
  have size : (∑ i, f i) = 32 := by simp [f,sum_add_distrib,column_sum,n]
  have zero : (∑ i, f i • i) = (0 : Fin 5) := by
    simp only [f,add_smul,sum_add_distrib,column_moment,zero_add]
  simp only [Fin.sum_univ_succ,univ_unique,sum_singleton,← add_assoc] at size zero
  exact choices (f 0) (f 1) (f 2) (f 3) (f 4) size (h t ne 0) (h t ne 1) (h t ne 2)
    (h t ne 3) (h t ne 4) zero

theorem FifthRule.swap (h : FifthRule a b) : FifthRule b a :=
  fun t ne i => by rw [add_comm,h t ne]

end ConductorDescent.Interval.SignedEven
