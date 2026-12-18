module

public import ConductorDescent.Interval.NineteenShapes
import Mathlib.Data.ZMod.Defs

/-!
# Changing the digit unit

Rescaling both rows by the same unit preserves the lag conditions
and can place a chosen bias at digit one.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

/-- Write a word in units of the specified nonzero digit. -/
@[expose]
def units (i : Fin 5) (e : G → Fin 5) (x : G) : Fin 5 := (i * i * i) * e x

private theorem inverse_digit : ∀ i : Fin 5, i ≠ 0 → ∀ x y : Fin 5,
    i * i * i * x = y ↔ x = i * y := by decide

theorem nonzero_mul : ∀ i : Fin 5, i ≠ 0 → ∀ x : Fin 5, x ≠ 0 → i * x ≠ 0 := by decide

omit [Group G] in
theorem units_count (e : G → Fin 5) (ne : i ≠ 0) (d : Fin 5) :
    digitCount (units i e) d = digitCount e (i*d) := by
  simp only [value_count,units,inverse_digit i ne]

theorem units_tally (e f : G → Fin 5) (ne : i ≠ 0) (t : G) (d : Fin 5) :
    tally (units i e) (units i f) t d = tally e f t (i*d) := by
  have eq (w : G → Fin 5) :
      differenceWord (units i w) t = units i (differenceWord w t) := by
    funext x
    simp only [differenceWord,units, mul_sub]
  rw [tally,tally,eq,eq,units_count _ ne,units_count _ ne]

theorem TallyConditions.in_units (h : TallyConditions e f) (ne : i ≠ 0) :
    TallyConditions (units i e) (units i f) := by
  refine ⟨h.size,?_,?_⟩
  · intro t ht
    rw [units_tally _ _ ne,mul_zero,h.zero t ht]
  intro t ht d hd
  rw [units_tally _ _ ne]
  exact h.other t ht _ (nonzero_mul i ne d hd)

end ConductorDescent.Interval.Nineteen
