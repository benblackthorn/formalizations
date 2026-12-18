module

public import ConductorDescent.SmallNorm.TernaryClock
public import ConductorDescent.SmallNorm.TernaryContrasts
public import Mathlib.Data.ZMod.Defs

/-!
# Cyclic order of the ten lags

The powers of two run through the units of the field of order eleven.
Changing a clock rotates this order. Negating the time unit
rotates the order by five positions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Fin.CommRing

universe u

variable {G : Type u} [Group G] {e f : Fin 11 ≃ G} {z w y : ℂ}

/-- Lag number i has time coordinate 2^i modulo eleven. -/
@[expose]
def lag (i : Fin 10) : Fin 11 := (2 : Fin 11) ^ i.val

theorem lag_add : ∀ i j, lag (i + j) = lag i * lag j := by decide

theorem lag_opp : ∀ i, lag (i + 5) = -lag i := by decide

theorem lag_nonzero : ∀ i, lag i ≠ 0 := by decide

theorem Clock.same (a : Clock e) (b : Clock f) :
    ∃ j : Fin 10, ∀ i, e (lag i) = f (lag (i + j)) := by
  obtain ⟨r, ne, h⟩ := b.unit a
  have units : ∀ x : Fin 11, x ≠ 0 → ∃ i, lag i = x := by decide
  obtain ⟨j, rfl⟩ := units r ne
  exact ⟨j, fun i => by rw [h, lag_add, mul_comm]⟩

theorem Clock.negative (a : Clock e) (i : Fin 10) :
    e (lag (i + 5)) = (e (lag i))⁻¹ := by
  rw [lag_opp, eq_inv_iff_mul_eq_one, ← a.add, neg_add_cancel, a.zero]

theorem Clock.off (a : Clock e) (i : Fin 10) : e (lag i) ≠ 1 :=
  fun h => lag_nonzero i (e.injective (h.trans a.zero.symm))

theorem cubic_choices (hw : IsPrimitiveRoot w 3) (hy : IsPrimitiveRoot y 3) :
    y = w ∨ y = star w := by
  obtain ⟨i, hi, rfl⟩ := hw.eq_pow_of_pow_eq_one hy.pow_eq_one
  interval_cases i
  · exact (hy.ne_one (by decide) (pow_zero w)).elim
  · exact Or.inl (pow_one w)
  apply Or.inr
  rw [star_eq_inv (by decide : 3 ≠ 0) hw.pow_eq_one,
    ← mul_eq_one_iff_eq_inv₀ (hw.ne_zero (by decide)), ← pow_succ]
  exact hw.pow_eq_one

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
