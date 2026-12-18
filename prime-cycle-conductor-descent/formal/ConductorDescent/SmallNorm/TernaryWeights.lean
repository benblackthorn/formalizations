module

public import ConductorDescent.SmallNorm.TernaryUnits

/-!
# The six weights on a single product

Mode zero gives the first comparison and mode one the quadratic
comparison. Modes two through five give the individual contrasts
at the four nonidentity fifth roots. Coefficients are the least
nonnegative representatives modulo seven.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {z w : ℂ}

/-- Coefficient at the fifth-root exponent d in mode m. -/
@[expose]
def alpha (m d : ℕ) :=
  if m = 0 then if d = 0 then 1 else 5
  else if m = 1 then if d = 0 then 0 else if d = 1 ∨ d = 4 then 6 else 1
  else if d = 0 then 1 else if m = d + 1 then 6 else 0

theorem alpha_small (m d : ℕ) : alpha m d < 7 := by
  unfold alpha
  split_ifs <;> decide

theorem mark_small (m : ℕ) : alpha m 0 ≤ 1 := by
  unfold alpha
  split_ifs <;> first | decide | contradiction

/-- Marked differences with coefficients in the indicated mode. -/
@[expose]
noncomputable def weighted (A : G → ℂ) (t : G) (z w : ℂ) (m : ℕ) :=
  ∑ d : Fin 5, (alpha m d.val : ZMod 7) * difference A t (z ^ d.val) w

private theorem expanded (A : G → ℂ) (t : G) (z w : ℂ) (m : ℕ) :
    weighted A t z w m =
      alpha m 0 * difference A t 1 w + alpha m 1 * difference A t z w +
      alpha m 2 * difference A t (z ^ 2) w + alpha m 3 * difference A t (z ^ 3) w +
      alpha m 4 * difference A t (z ^ 4) w := by
  rw [weighted, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rfl

private theorem five : (5 : ZMod 7) = -2 := by decide
private theorem six : (6 : ZMod 7) = -1 := by decide

theorem weighted_main (A : G → ℂ) (t : G) (z w : ℂ) : weighted A t z w 0 = main A t z w := by
  rw [expanded, main_eq]
  simp [alpha]
  rw [five]
  ring

theorem weighted_quadratic (A : G → ℂ) (t : G) (z w : ℂ) :
    weighted A t z w 1 = quadratic A t z w := by
  rw [expanded, quadratic]
  simp [alpha, delta]
  rw [six]
  ring

theorem weighted_single (A : G → ℂ) (t : G) (z w : ℂ) {j : ℕ} (lo : 0 < j) (hi : j < 5) :
    weighted A t z w (j + 1) = delta A t (z ^ j) w := by
  rw [expanded, delta]
  interval_cases j <;> norm_num [alpha] <;> rw [six] <;> ring

/-- One product with its sign determined by the cubic exponent. -/
@[expose]
noncomputable def term (z w x : ℂ) (m : ℕ) : ZMod 7 :=
  ∑ d : Fin 5, (alpha m d.val : ZMod 7) *
    ((if x = z ^ d.val then 1 else 0) - if x = z ^ d.val * w then 1 else 0)

private theorem away (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) (d : ℕ) :
    1 ≠ z ^ d * w := by
  intro eq
  have p : w ^ 5 = 1 := by
    have h := congrArg (fun x : ℂ => x ^ (5 : ℕ)) eq.symm
    rw [mul_pow, pow_right_comm z d, hz.pow_eq_one, one_pow, one_mul, one_pow] at h
    exact h
  exact (by decide : ¬3 ∣ 5) (hw.dvd_of_pow_eq_one _ p)

private theorem principal (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) (m : ℕ) :
    term z w 1 m = alpha m 0 := by
  rw [term, sum_eq_single (0 : Fin 5)]
  · simp [hw.ne_one (by decide) |>.symm]
  · intro d _ hd
    have ne : 1 ≠ z ^ d.val := by
      intro eq
      exact hd (Fin.ext (hz.pow_inj d.isLt (by decide) (eq.symm.trans (pow_zero z).symm)))
    simp [ne, away hz hw]
  simp

variable {e : Fin 11 ≃ G}

theorem weighted_count (A : G → ℂ) (c : Clock e) (x : G) (t : Fin 11)
    (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) (m : ℕ) :
    weighted A (e t) z w m =
      (∑ i, term z w (fromSite e x A i * star (fromSite e x A (i + t))) m) + alpha m 0 := by
  rw [← principal hz hw m, weighted]
  simp only [term, difference, marked, c.count x A, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [sum_comm (f := fun (i : Fin 11) (d : Fin 5) => (alpha m d.val : ZMod 7) *
    ((if fromSite e x A i * star (fromSite e x A (i + t)) = z ^ d.val then 1 else 0) -
      if fromSite e x A i * star (fromSite e x A (i + t)) = z ^ d.val * w then 1 else 0)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_sub_distrib]
  ring

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
