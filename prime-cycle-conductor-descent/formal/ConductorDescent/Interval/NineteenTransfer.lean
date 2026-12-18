module

public import ConductorDescent.Interval.NineteenUnits
public import ConductorDescent.Interval.NineteenCosts
import ConductorDescent.Interval.NineteenSteps
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Bias propagates to the triple lag

In units of a biased digit the three-step test forces another
bias at the triple lag. If the double lag is biased too, its
biased digit has to double.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

/-- The lag profile has a digit with multiplicity twenty-two. -/
@[expose]
def Biased (e f : G → Fin 5) (t : G) : Prop := ∃ i, Bias (tally e f t) i

theorem biased_units (e f : G → Fin 5) (t : G) (ne : i ≠ 0) :
    Biased (units i e) (units i f) t ↔ Biased e f t := by
  constructor
  · rintro ⟨d,dn,eq⟩
    rw [units_tally _ _ ne] at eq
    exact ⟨i*d,nonzero_mul i ne d dn,eq⟩
  rintro ⟨d,dn,eq⟩
  have inverse : ∃ j : Fin 5, j ≠ 0 ∧ i * j = d := by
    have all : ∀ x : Fin 5, x ≠ 0 → ∀ y, y ≠ 0 → ∃ z, z ≠ 0 ∧ x * z = y := by decide
    exact all i ne d dn
  obtain ⟨j,jn,rfl⟩ := inverse
  exact ⟨j,jn,(units_tally _ _ ne _ _).trans eq⟩

namespace TallyConditions

variable (h : TallyConditions e f)
include h

theorem order (ne : t ≠ 1) : orderOf t = 19 := by
  have prime : (Fintype.card G).Prime := by rw [h.size]; decide
  have ord := ((Nat.dvd_prime prime).mp (orderOf_dvd_card (x := t))).resolve_left
    (fun eq => ne (orderOf_eq_one_iff.mp eq))
  exact ord.trans h.size

theorem low_powers (ne : t ≠ 1) : t ^ 2 ≠ 1 ∧ t ^ 3 ≠ 1 := by
  have ord := h.order ne
  constructor <;> intro eq <;>
    have bad := orderOf_dvd_of_pow_eq_one eq <;> rw [ord] at bad <;> revert bad <;> decide

private theorem normalized (ne : t ≠ 1) (hot : tally e f t 1 = 22) :
    Biased e f (t^3) ∧ (Biased e f (t^2) → tally e f (t^2) 2 = 22) := by
  obtain ⟨square,cube⟩ := h.low_powers ne
  have p := h.profile square
  obtain ⟨two,three⟩ := costs e f t
  rw [(h.profile ne).initial hot] at two three
  rw [(p.double two).1] at three
  exact ⟨(h.profile cube).triple three,p.doubled two⟩

theorem propagate (ne : t ≠ 1) (hot : Bias (tally e f t) i) :
    Biased e f (t^3) ∧ (Biased e f (t^2) → Bias (tally e f (t^2)) (i*2)) := by
  have first : tally (units i e) (units i f) t 1 = 22 := by
    rw [units_tally _ _ hot.1,mul_one,hot.2]
  obtain ⟨cube,square⟩ := (h.in_units hot.1).normalized ne first
  refine ⟨(biased_units _ _ _ hot.1).mp cube,fun both => ?_⟩
  have eq := square ((biased_units _ _ _ hot.1).mpr both)
  rw [units_tally _ _ hot.1] at eq
  exact ⟨nonzero_mul i hot.1 2 (by decide),eq⟩

end TallyConditions

end ConductorDescent.Interval.Nineteen
