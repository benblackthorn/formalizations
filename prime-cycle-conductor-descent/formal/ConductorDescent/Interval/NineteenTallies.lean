module

public import ConductorDescent.Applications.DigitCounts

/-!
# The digit data after removing sevens

Keep the two corrections apart from the actual differences.
Their contribution will be restored in inner products.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

/-- The number of directed differences with this value, counting both rows. -/
@[expose]
def tally (e f : G → Fin 5) (t : G) (d : Fin 5) : ℕ :=
  digitCount (differenceWord e t) d + digitCount (differenceWord f t) d

/-- Four copies of each digit once the row is completed. -/
@[expose]
def Content (e : G → Fin 5) : Prop :=
  ∀ d, digitCount e d + (if d = 0 then 1 else 0) = 4

/-- The bin restrictions at all nonidentity lags. Symmetry requires no
row counts, so keep the latter separate. -/
structure TallyConditions (e f : G → Fin 5) : Prop where
  size : Fintype.card G = 19
  zero : ∀ t, t ≠ 1 → tally e f t 0 = 6
  other : ∀ t, t ≠ 1 → ∀ d, d ≠ 0 → tally e f t d % 7 = 1

/-- The conditions on two projected words of length nineteen. -/
structure Histograms (e f : G → Fin 5) : Prop where
  size : Fintype.card G = 19
  left : Content e
  right : Content f
  zero : ∀ t, t ≠ 1 → tally e f t 0 = 6
  other : ∀ t, t ≠ 1 → ∀ d, d ≠ 0 → tally e f t d % 7 = 1

theorem Histograms.conditions (h : Histograms e f) : TallyConditions e f :=
  ⟨h.size,h.zero,h.other⟩

omit [Group G] in
theorem value_count (e : G → Fin 5) (d : Fin 5) :
    digitCount e d = ∑ x, if e x = d then 1 else 0 := by
  rw [digitCount, card_filter]

omit [Group G] in
theorem sum_counts {M : Type*} [AddCommMonoid M] (e : G → Fin 5) (w : Fin 5 → M) :
    ∑ d, digitCount e d • w d = ∑ x, w (e x) := by
  conv_rhs => rw [← sum_fiberwise _ e]
  apply sum_congr rfl
  intro d _
  rw [digitCount, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2.symm

theorem tally_sum {M : Type*} [AddCommMonoid M] (e f : G → Fin 5) (t : G) (w : Fin 5 → M) :
    ∑ d, tally e f t d • w d =
      (∑ x, w (differenceWord e t x)) + ∑ x, w (differenceWord f t x) := by
  simp only [tally,add_smul,sum_add_distrib,sum_counts]

end ConductorDescent.Interval.Nineteen
