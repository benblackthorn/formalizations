module

public import ConductorDescent.SmallNorm.TernaryUniform
import ConductorDescent.Interval.Realization

/-!
# Directed contrasts at order eleven

Each row contributes one mark at the identity. Compare its marked
counts at two letters in the same cubic coset, then subtract the
same difference after multiplication by a fifth root. Under
uniformity the two rows have opposite contrasts at each nonidentity
lag. The first two comparisons
use the constant and quadratic characters on the four units modulo five.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {t : G} {q z w : ℂ}

/-- One corrected multiplicity, modulo seven. -/
@[expose]
noncomputable def marked (A : G → ℂ) (t : G) (q : ℂ) : ZMod 7 :=
  (if 1 = q then 1 else 0) + ((products t A).count q : ZMod 7)

/-- Difference between two entries in a cubic coset. -/
@[expose]
noncomputable def difference (A : G → ℂ) (t : G) (q w : ℂ) :=
  marked A t q - marked A t (q * w)

/-- The change in a difference under fifth-root translation. -/
@[expose]
noncomputable def delta (A : G → ℂ) (t : G) (q w : ℂ) :=
  difference A t 1 w - difference A t q w

/-- Twice the sum of the four contrasts gives principal coefficient one modulo seven. -/
@[expose]
noncomputable def main (A : G → ℂ) (t : G) (z w : ℂ) :=
  2 * (delta A t z w + delta A t (z ^ 2) w +
    delta A t (z ^ 3) w + delta A t (z ^ 4) w)

/-- Sum of the four contrasts weighted by the quadratic character modulo five. -/
@[expose]
noncomputable def quadratic (A : G → ℂ) (t : G) (z w : ℂ) :=
  delta A t z w - delta A t (z ^ 2) w - delta A t (z ^ 3) w + delta A t (z ^ 4) w

theorem pooled_cast (A B : G → ℂ) (t : G) (q : ℂ) :
    (Ten.Fibre.pooled A B t q : ZMod 7) = marked A t q + marked B t q := by
  simp only [Ten.Fibre.pooled, marked, Nat.cast_add]
  split <;> push_cast <;> ring

theorem difference_shift (u : Uniform A B) (ne : t ≠ 1) (x : ℂ)
    (hq : q ∈ roots 5) (hw : w ∈ roots 3) :
    difference A t x w + difference B t x w =
      difference A t (q * x) w + difference B t (q * x) w := by
  have same : x ^ 3 = (x * w) ^ 3 := by rw [mul_pow, show w ^ 3 = 1 from hw, mul_one]
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (u t ne x (x * w) same q hq)
  rw [Nat.cast_add, Nat.cast_add, pooled_cast, pooled_cast, pooled_cast, pooled_cast,
    ← mul_assoc q] at h
  unfold difference
  linear_combination h

theorem delta_add (u : Uniform A B) (ne : t ≠ 1) (hq : q ∈ roots 5) (hw : w ∈ roots 3) :
    delta A t q w + delta B t q w = 0 := by
  have h := difference_shift u ne 1 hq hw
  rw [mul_one] at h
  unfold delta
  linear_combination h

theorem main_add (u : Uniform A B) (ne : t ≠ 1) (hz : z ∈ roots 5) (hw : w ∈ roots 3) :
    main A t z w + main B t z w = 0 := by
  unfold main
  linear_combination 2 * delta_add u ne hz hw + 2 * delta_add u ne (letter_pow (j := 2) hz) hw +
    2 * delta_add u ne (letter_pow (j := 3) hz) hw + 2 * delta_add u ne (letter_pow (j := 4) hz) hw

theorem quadratic_add (u : Uniform A B) (ne : t ≠ 1) (hz : z ∈ roots 5) (hw : w ∈ roots 3) :
    quadratic A t z w + quadratic B t z w = 0 := by
  unfold quadratic
  linear_combination delta_add u ne hz hw - delta_add u ne (letter_pow (j := 2) hz) hw -
    delta_add u ne (letter_pow (j := 3) hz) hw + delta_add u ne (letter_pow (j := 4) hz) hw

theorem main_eq (A : G → ℂ) (t : G) (z w : ℂ) :
    main A t z w =
      difference A t 1 w - 2 * (difference A t z w + difference A t (z ^ 2) w +
        difference A t (z ^ 3) w + difference A t (z ^ 4) w) := by
  unfold main delta
  have seven : (7 : ZMod 7) = 0 := by decide
  linear_combination difference A t 1 w * seven

theorem marked_star (A : G → ℂ) (t : G) (q : ℂ) :
    marked A t⁻¹ (star q) = marked A t q := by
  have one : 1 = star q ↔ 1 = q := by
    simpa only [star_one] using (star_inj (x := (1 : ℂ)) (y := q))
  simp only [marked, one]
  rw [products, products, count_rowBag, count_rowBag, occurrences,
    occurrences, card_filter, card_filter, ← Equiv.sum_comp (Equiv.mulRight t)]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
  have eq : A (i * t) * star (A i) = star (A i * star (A (i * t))) := by
    rw [star_mul, star_star]
  simp only [eq, star_inj]

theorem difference_star (A : G → ℂ) (t : G) (q w : ℂ) :
    difference A t⁻¹ (star q) (star w) = difference A t q w := by
  rw [difference, difference, ← star_mul', marked_star, marked_star]

theorem delta_star (A : G → ℂ) (t : G) (q w : ℂ) :
    delta A t⁻¹ (star q) (star w) = delta A t q w := by
  have h := difference_star A t 1 w
  rw [star_one] at h
  rw [delta, h, difference_star, delta]

theorem main_star (A : G → ℂ) (t : G) (z w : ℂ) :
    main A t⁻¹ (star z) (star w) = main A t z w := by
  simp only [main, ← star_pow, delta_star]

theorem quadratic_star (A : G → ℂ) (t : G) (z w : ℂ) :
    quadratic A t⁻¹ (star z) (star w) = quadratic A t z w := by
  simp only [quadratic, ← star_pow, delta_star]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
