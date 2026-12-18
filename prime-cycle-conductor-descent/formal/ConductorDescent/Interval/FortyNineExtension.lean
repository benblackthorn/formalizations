module

public import ConductorDescent.Interval.FortyNineLoose
public import ConductorDescent.Interval.MotionCombine

/-!
# Taking roots of the coefficients

Enlarge the working alphabet by a factor of seven.
Take one seventh root for each coefficient of the
integral system, before combining the directions.
Thus equal differences remain equal.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {f : Place → Label k}

/-- Inclusion of the original alphabet into the enlarged one. -/
@[expose]
noncomputable def includeLabels (hk : k ≠ 0) : Label k →+ Label (7 * k) where
  toFun x := read (mul_ne_zero (by decide) hk)
    (letter_of_dvd (Nat.dvd_mul_left k 7) (root_value x))
  map_zero' := value_injective rfl
  map_add' _ _ := value_injective rfl

theorem included (hk : k ≠ 0) (x : Label k) : value (includeLabels hk x) = value x := rfl

private theorem seventh (hk : k ≠ 0) (x : Label k) :
    ∃ y : Label (7 * k), (7 : ℕ) • y = includeLabels hk x := by
  let : NeZero k := ⟨hk⟩
  have pos := mul_ne_zero (by decide : (7 : ℕ) ≠ 0) hk
  have prim := root_primitive _ pos
  have small := prim.pow (Nat.pos_of_ne_zero pos) (show 7 * k = 7 * k from rfl)
  obtain ⟨j, _, eq⟩ := small.eq_pow_of_pow_eq_one (ξ := value x) (root_value x)
  refine ⟨read pos (letter_pow (j := j) prim.pow_eq_one), value_injective ?_⟩
  rw [value_pow, value_read, pow_right_comm, included]
  exact eq

theorem extend (hk : k ≠ 0) (h : Loose f) :
    ∃ u : Place → Label (7 * k), Fits f u ∧
      ∀ i, (49 : ℕ) • u i = (7 : ℕ) • includeLabels hk (f i) := by
  obtain ⟨I, _, v, c, fit, eq⟩ := h
  choose b hb using fun i => seventh hk (c i)
  refine ⟨_, combine fit b, fun j => ?_⟩
  have mapped := congrArg (includeLabels hk) (eq j)
  rw [map_nsmul, map_sum, map_nsmul] at mapped
  rw [← mapped, show (49 : ℕ) = 7 * 7 from rfl, mul_smul]
  apply congrArg ((7 : ℕ) • ·)
  rw [smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_comm, hb, map_zsmul]

end ConductorDescent.Interval.FortyNine
