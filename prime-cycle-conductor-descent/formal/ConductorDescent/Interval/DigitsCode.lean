module

public import ConductorDescent.Boundary.Roots

/-!
# Two digits for a forty-ninth root

The first digit records the seventh power. The second runs
through seven colours at each fixed first digit.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

/-- The first digit of an exponent. -/
@[expose]
def grade (j : Fin 49) : Fin 7 := ⟨j.val % 7, Nat.mod_lt _ (by decide)⟩

/-- The exponent with the prescribed grade and colour. -/
@[expose]
def join (d c : Fin 7) : Fin 49 := ⟨d.val + 7 * c.val, by omega⟩

theorem grade_join (d c : Fin 7) : grade (join d c) = d := by
  exact (by decide : ∀ d c, grade (join d c) = d) d c

/-- An occurrence can be indexed by both digits together. -/
@[expose]
def digits : (Fin 7 × Fin 7) ≃ Fin 49 where
  toFun p := join p.1 p.2
  invFun j := (grade j, ⟨j.val / 7, by omega⟩)
  left_inv := by decide
  right_inv := by decide

theorem grade_sub (x y : Fin 49) : grade (x - y) = grade x - grade y := by
  have eq : ∀ a b, grade (a - b) = grade a - grade b := by decide +kernel
  exact eq x y

/-- Evaluate an exponent at a fixed primitive root. -/
@[expose]
noncomputable def phase (j : Fin 49) : ℂ := root 49 ^ j.val

theorem phase_zero : phase 0 = 1 := pow_zero _

theorem phase_inj : Function.Injective phase := fun i j h =>
  Fin.ext ((root_primitive 49 (by decide)).pow_inj i.isLt j.isLt h)

theorem phase_sub (i j : Fin 49) : phase (i - j) = phase i * star (phase j) := by
  have h := root_primitive 49 (by decide)
  have hj : phase j ∈ roots 49 := letter_pow h.pow_eq_one
  rw [star_eq_inv (by decide : 49 ≠ 0) hj, ← div_eq_mul_inv, eq_div_iff
    (letter_ne_zero (by decide : 49 ≠ 0) hj)]
  unfold phase
  rw [← pow_add, ← pow_mod_orderOf, ← h.eq_orderOf, ← Fin.val_add, sub_add_cancel]

theorem phase_grade (i : Fin 49) : phase i ^ 7 = (root 49 ^ 7) ^ (grade i).val := by
  have h : IsPrimitiveRoot (root 49 ^ 7) 7 := (root_primitive _ (by decide)).pow (by decide) rfl
  rw [phase, pow_right_comm, ← pow_mod_orderOf, ← h.eq_orderOf]
  rfl

theorem phase_base (i : Fin 49) : phase i ∈ roots 7 ↔ grade i = 0 := by
  have h : IsPrimitiveRoot (root 49 ^ 7) 7 := (root_primitive _ (by decide)).pow (by decide) rfl
  change phase i ^ 7 = 1 ↔ _
  rw [phase_grade]
  exact ⟨fun e => Fin.ext (h.pow_inj (grade i).isLt (by decide : 0 < 7)
    (e.trans (pow_zero _).symm)), fun e => by rw [e]; exact pow_zero _⟩

theorem encode {G : Type u} {W : G → ℂ} (row : IsRow 49 W) :
    ∃ e : G → Fin 49, W = phase ∘ e := by
  choose j lt eq using fun x => (root_primitive 49 (by decide)).eq_pow_of_pow_eq_one (row x)
  exact ⟨fun x => ⟨j x, lt x⟩, funext fun x => (eq x).symm⟩

end ConductorDescent.Interval.Digits
