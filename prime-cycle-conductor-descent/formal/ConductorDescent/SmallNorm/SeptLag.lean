module

public import ConductorDescent.SmallNorm.CubicShift
public import ConductorDescent.SmallNorm.SeptDeltas
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.PowerImages

/-!
# Seventh-root invariance at every lag

Apply the invariance to the actual corrected lists before taking
fifth powers. This gives the congruence of the two pooled
differences, including the two marks in the principal column.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}
  {e : Fin 10 ≃ G} {d : Bool} {q : ℂ}

/-- Congruence at the nonidentity lags, for every seventh-root translate. -/
@[expose]
def Uniform (A B : G → ℂ) : Prop :=
  ∀ t, t ≠ 1 → ∀ a b : ℂ, a ^ 3 = b ^ 3 → ∀ q ∈ roots 7,
    (pooled A B t a + pooled A B t (q * b)) % 5 =
      (pooled A B t b + pooled A B t (q * a)) % 5

private theorem fifth (A B : G → ℂ) (t : G) (z : ℂ) :
    powerCount 5 z (rowBag (correctedList A B t)) =
      pooled (fun x => A x ^ 5) (fun x => B x ^ 5) t z := by
  have eq : (fun u => correctedList A B t u ^ 5) =
      correctedList (fun x => A x ^ 5) (fun x => B x ^ 5) t := by
    funext u
    rcases u with (_ | x) | (_ | x) <;> simp [correctedList, completedRow, mul_pow, star_pow]
  rw [powerCount, rowBag, Multiset.map_map, show (· ^ 5) ∘ correctedList A B t = _ from eq,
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

/-- Recover the lag congruences after proving seventh-root invariance
for the original corrected lists. -/
theorem uniform_of_translation
    (h : ∀ t, t ≠ 1 → ∀ r ∈ roots 7, SameCounts 5 (rowBag (correctedList A B t))
      ((rowBag (correctedList A B t)).map (r * ·))) :
    Uniform (fun x => A x ^ 5) (fun x => B x ^ 5) := by
  intro t ne a b same q hq
  have hr : q ^ 4 ∈ roots 7 := letter_pow hq
  have nz := letter_ne_zero (by decide : 7 ≠ 0) hr
  have rc (z : ℂ) : z / (q ^ 4) ^ 5 = q * z := by
    rw [div_eq_iff (pow_ne_zero 5 nz), mul_comm q z, mul_assoc, ← pow_mul, ← pow_succ',
      show 4 * 5 + 1 = 7 * 3 by decide, pow_mul, show q ^ 7 = 1 from hq, one_pow, mul_one]
  simpa only [count_scale nz, rc, fifth] using h t ne (q ^ 4) hr a b same

theorem uniform (hk : 0 < k) (three : 3 ∣ k) (seven : 7 ∣ k)
    (small : ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p = 5 ∨ p = 7)
    (h : (A, B) ∈ legendrePairs k G) : Uniform (fun x => A x ^ 5) (fun x => B x ^ 5) := by
  apply uniform_of_translation
  intro t ne r hr
  have row := corrected_row (P := (A, B)) h.1 h.2.1 t
  exact shift_counts (by decide) (by decide) (by decide) hk three seven small
    (letters_rowBag _ row) (corrected_zero h ne) hr

theorem principal_contrast (h : Uniform A B) (c : Clock d e) (x y : G)
    (hq : q ∈ roots 7) (ne : q ≠ 1) :
    Equal (ratios (based e x A) d 1) (ratios (based e y B) d 1)
      (ratios (based e x A) d q) (ratios (based e y B) d q) := by
  intro j hj low r
  have nonzero : e r.succ ≠ 1 := fun eq =>
    Fin.succ_ne_zero r (e.injective (eq.trans c.one.symm))
  have p := h (e r.succ) nonzero 1 (root 3 ^ j) (by rw [one_pow, period_cube]) q hq
  have diff : 1 ≠ root 3 ^ j := by
    intro eq
    have := phase_equal ((pow_zero (root 3)).trans eq)
    omega
  have prod : 1 ≠ q * root 3 ^ j := by
    intro eq
    apply ne
    exact coprime_roots (by decide : Nat.Coprime 3 7) (by
      have h3 := congrArg (· ^ 3) eq
      rw [one_pow, mul_pow, period_cube, mul_one] at h3
      exact h3.symm) hq
  simp only [pooled, ite_true, ite_eq_right diff, ite_eq_right prod,
    mul_one, ite_eq_right ne.symm, zero_add, c.count x A, c.count y B, ← add_assoc] at p
  simpa only [ratios, pow_zero, mul_one, one_mul, ← add_assoc] using p

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
