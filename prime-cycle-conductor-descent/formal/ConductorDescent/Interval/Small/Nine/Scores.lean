module

public import ConductorDescent.Interval.Small.Nine.Coverage
import ConductorDescent.Interval.StrictOutside
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.StrictRatios

/-!
# A linear test using only products in the base coset
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ a b c x y : ℂ} {i j s l : ℕ}


omit [Group G] in
theorem cosets (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 9)
    (legal : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    Cover 105 2 1 (rowBag A) := by
  rcases inventory ho least size legal sign with u | u | u <;> exact u.cover (by decide) (by decide)

/-- Weight of the exponent difference within a coset, zero between different cosets. -/
@[expose]
def entry (w : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i / 105 = j / 105 then w ((i % 105 + 105 - j % 105) % 105) else 0

theorem entry_eq (h : IsPrimitiveRoot ξ 105) {w : ℕ → ℤ} (test : IntegralTest w) (sep : Apart a b)
    (hi : i < 315) (hj : j < 315) (nz : read ξ a b j ≠ 0) :
    value ξ w (read ξ a b i / read ξ a b j) = entry w i j := by
  unfold entry
  split
  · rename_i eq
    have hit : read ξ a b i / read ξ a b j = ξ ^ (i % 105 + 105 - j % 105) := by
      apply (div_eq_iff nz).2
      rw [read, read, eq, mul_left_comm, ← pow_add, Nat.sub_add_cancel (by omega), pow_add,
        h.pow_eq_one, mul_one]
    rw [hit, value_power h]
  rename_i ne
  have miss : ¬ ∃ u : Fin 105, ξ ^ u.val = read ξ a b i / read ξ a b j := by
    rintro ⟨u, eq⟩
    have e := congrArg (· ^ 105) ((eq_div_iff nz).mp eq)
    simp only [read, mul_pow, pow_right_comm ξ _ 105, h.pow_eq_one, one_pow, one_mul, mul_one] at e
    exact ne (sep.inject (by omega) (by omega) e.symm)
  apply (test.weight h).1
  intro he
  obtain ⟨u, hu, eq⟩ := h.eq_pow_of_pow_eq_one he
  exact miss ⟨⟨u, hu⟩, eq⟩

/-- Charge one correction to each row. -/
@[expose]
noncomputable def score (ξ : ℂ) (w : ℕ → ℤ) (A : G → ℂ) (g : G) : ℤ :=
  w 0 + ∑ y, value ξ w (A y * star (A (y * g)))

theorem cancel (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (l : Cover 105 2 1 (rowBag A)) (r : Cover 105 2 1 (rowBag B))
    (h : IsPrimitiveRoot ξ 105) {w : ℕ → ℤ} (test : IntegralTest w)
    (nt : t ≠ 1) : score ξ w A t + score ξ w B t = 0 := by
  have few := (Cover.corrected l r ho.pos.ne' pair.1 pair.2.1 t).image
  have row := Interval.corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have hit := (test.weight h).vanish ho (letters_rowBag _ row) (Interval.corrected_zero pair nt)
    (few.trans (by decide))
  rw [rowBag, Multiset.map_map] at hit
  change ∑ i, value ξ w (correctedList A B t i) = 0 at hit
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hit
  have one : value ξ w 1 = w 0 := by simpa using value_power h w 0
  unfold score
  rw [← one]
  exact hit

end ConductorDescent.Interval.Small.NineSites
