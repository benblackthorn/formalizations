module

public import ConductorDescent.SmallNorm.TernaryTranslate
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Test

/-!
# Uniformity modulo seven in every fifth-root direction

The two marks in the corrected list both contribute to the
principal count. They are retained after taking seventh powers.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary ConductorDescent.Interval Finset Ten.Fibre

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

/-- Congruence at the nonidentity lags, for every fifth-root translate. -/
@[expose]
def Uniform (A B : G → ℂ) : Prop :=
  ∀ t, t ≠ 1 → ∀ a b : ℂ, a ^ 3 = b ^ 3 → ∀ q ∈ roots 5,
    (pooled A B t a + pooled A B t (q * b)) % 7 =
      (pooled A B t b + pooled A B t (q * a)) % 7

private theorem seventh (A B : G → ℂ) (t : G) (z : ℂ) :
    powerCount 7 z (rowBag (correctedList A B t)) =
      pooled (fun x => A x ^ 7) (fun x => B x ^ 7) t z := by
  have eq : (fun u => correctedList A B t u ^ 7) =
      correctedList (fun x => A x ^ 7) (fun x => B x ^ 7) t := by
    funext u
    rcases u with (_ | x) | (_ | x) <;> simp [correctedList, completedRow, mul_pow, star_pow]
  rw [powerCount, rowBag, Multiset.map_map, show (· ^ 7) ∘ correctedList A B t = _ from eq,
    ← rowBag, count_rowBag, occurrences, card_filter, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_option, pooled, products, products, count_rowBag, count_rowBag, occurrences,
    occurrences, card_filter, card_filter]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some]
  rw [add_add_add_comm, ← add_assoc]
  by_cases one : (1 : ℂ) = z
  · subst z
    norm_num
  simp [one]

theorem Separated.uniform_mod_seven (h : Separated A B) (hk : 0 < k)
    (pair : (A, B) ∈ legendrePairs k G) :
    Uniform (fun x => A x ^ 7) (fun x => B x ^ 7) := by
  intro t ne a b same q hq
  have row := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have hr : q ^ 2 ∈ roots 5 := letter_pow hq
  have nz := letter_ne_zero (by decide : 5 ≠ 0) hr
  have rc (z : ℂ) : z / (q ^ 2) ^ 7 = q * z := by
    rw [div_eq_iff (pow_ne_zero 7 nz), mul_comm q z, mul_assoc, ← pow_mul, ← pow_succ',
      show 2 * 7 + 1 = 5 * 3 by decide, pow_mul, show q ^ 5 = 1 from hq, one_pow, mul_one]
  simpa only [count_scale nz, rc, seventh] using
    translated hk (letters_rowBag _ row) (h t ne) hr a b same

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
