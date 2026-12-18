module

public import ConductorDescent.Statements.SquareMinors
import ConductorDescent.Support.MinorCut
import ConductorDescent.Further.Matrix.Divisors

/-!
# Odd divisors of a square minor

Padding by unit rows would lose the factor of two for a proper minor.
Keep the two numbers of chosen columns separate until the last step.
-/

public section

namespace ConductorDescent

open Comparison Further.Minors
open scoped Classical

private theorem laplace_share {t a b c : ℕ} (i : ℕ)
    (count : a + b + c = t) (pos : 1 ≤ c) : c.choose i * 2 ^ (a + b) ≤ 2 ^ (t - 1) := by
  have le := Nat.mul_le_mul_right (2 ^ (a + b)) (half_share pos i)
  rw [← pow_add, show c + (a + b) = t - 1 + 1 by omega, pow_succ', mul_assoc] at le
  exact Nat.le_of_mul_le_mul_left le (by decide)

theorem laplace_bound :
  ∀ (h t : ℕ) [NeZero h] (M : Comparisons h t) (J : Fin t ↪ Bool × Fin h),
    2 ≤ h → 1 ≤ t → (∀ i, (J i).2 ≠ 0) → HasCross M → minor M J ≠ 0 →
    let a := pureRows M false
    let b := pureRows M true
    let c := crossRows M
    let u := (Finset.univ.filter fun i => (J i).1 = false).card
    1 ≤ c ∧ a + b + c = t ∧ a ≤ u ∧ u ≤ a + c ∧
      (minor M J).natAbs ≤ c.choose (u - a) * 2 ^ (a + b) ∧
      c.choose (u - a) * 2 ^ (a + b) ≤ 2 ^ (t - 1) := by
  intro h t _ M J _ _ free cross nz a b c u
  obtain ⟨_, _, i, j, hi, hj, hc, f⟩ := cut_minor free nz
  change a + i = u at hi
  change b + j + u = t at hj
  change i + j = c at hc
  have pos := some_cross cross
  refine ⟨pos, by omega, by omega, by omega, ?_, laplace_share _ (by omega) pos⟩
  rw [show u - a = i by omega]
  exact f.size

private theorem proper {l t D : ℕ} (lt : t < 2 * (l + 1)) (le : D ≤ 2 ^ (t - 1)) :
    D ≤ (2 ^ l) ^ 2 := by
  rw [← pow_mul]
  exact le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem remove_two {l D : ℕ} (small : D ≤ 2 * (2 ^ l) ^ 2) (pos : 0 < D)
    (factor : Even D ∨ 2 ^ l = 1) {u : ℕ} (odd : Odd u) (dvd : u ∣ D) :
    u ≤ (2 ^ l) ^ 2 := by
  rcases factor with even | one
  · have both := (Nat.coprime_two_right.mpr odd).mul_dvd_of_dvd_of_dvd dvd
      (even_iff_two_dvd.mp even)
    have := (Nat.le_of_dvd pos both).trans small
    omega
  have le := (Nat.le_of_dvd pos dvd).trans small
  rw [one] at le ⊢
  obtain ⟨w, eq⟩ := odd
  norm_num at le ⊢
  omega

private theorem two_cross {d : ℤ} {k a b i j : ℕ} (l : a + i = k + 1)
    (r : b + j = k + 1) (sum : i + j = 2) (f : Factors d (Nat.choose 2 i) a b)
    (limit : d.natAbs ≤ comparisonBound (k + 2)) :
    d.natAbs ≤ (2 ^ k) ^ 2 ∨
      (a = k ∧ b = k ∧ d.natAbs ≤ comparisonBound (k + 2)) := by
  by_cases mid : i = 1
  · exact Or.inr ⟨by omega, by omega, limit⟩
  have one : Nat.choose 2 i = 1 := by
    rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl <;> decide
  have le := f.size
  rw [one, one_mul, show a + b = k + k by omega, pow_add, ← sq] at le
  exact Or.inl le

theorem cross_minor_cases :
  ∀ (h t : ℕ) [NeZero h] (M : Comparisons h t) (J : Fin t ↪ Bool × Fin h),
    2 ≤ h → 1 ≤ t → (∀ i, (J i).2 ≠ 0) → HasCross M → minor M J ≠ 0 →
    let l := h - 1
    let m := 2 ^ (h - 2)
    let c := crossRows M
    let D := (minor M J).natAbs
    ((t < 2 * l ∨ Even D ∨ m = 1) → ∀ u : ℕ, Odd u → u ∣ D → u ≤ m ^ 2) ∧
    (t = 2 * l → Odd D → 2 ≤ m →
      (c = 1 → D ≤ (2 * m - 1) * (m - 1)) ∧
      (c = 2 → D ≤ m ^ 2 ∨
        (pureRows M false = l - 1 ∧ pureRows M true = l - 1 ∧ D ≤ comparisonBound h)) ∧
      (3 ≤ c → 2 * D ≤ 3 * m ^ 2)) ∧
    (∀ u : ℕ, Odd u → u ∣ D → u ≤ comparisonBound h) := by
  intro h t _ M J low size free cross nz l m c D
  obtain ⟨k, eqk⟩ := Nat.exists_eq_add_of_le low
  rw [add_comm] at eqk
  subst h
  have bound := laplace_bound _ _ M J low size free cross nz
  have le : D ≤ 2 ^ (t - 1) := bound.2.2.2.2.1.trans bound.2.2.2.2.2
  have pos := Int.natAbs_pos.mpr nz
  obtain ⟨hu, hv, i, j, hi, hj, hc, f⟩ := cut_minor free nz
  have eq : l = k + 1 := rfl
  have small : 2 * (k + 1) ≤ t → t = 2 * (k + 1) := by omega
  by_cases lt : t < 2 * (k + 1)
  · have cap := proper lt le
    have each : ∀ u : ℕ, Odd u → u ∣ D → u ≤ m ^ 2 :=
      fun _ _ dvd => (Nat.le_of_dvd pos dvd).trans cap
    exact ⟨fun _ => each, fun h => (by omega), fun u odd dvd =>
      (each u odd dvd).trans (by rw [bound_eq]; exact Nat.le_add_right _ _)⟩
  have full := small (by omega)
  have left : pureRows M false + i = k + 1 := by omega
  have right : pureRows M true + j = k + 1 := by omega
  have split : Split (minor M J) (k + 1) c := ⟨_, _, i, j, left, right, hc, f⟩
  have cp := some_cross cross
  refine ⟨fun hyp _ odd dvd => remove_two (split.half cp) pos ?_ odd dvd,
    ?_, fun _ odd dvd => split.divisor cp nz odd dvd⟩
  · rcases hyp with lt' | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr h
  intro _ odd big
  have nod : ¬Even (minor M J) := fun e => (Nat.not_even_iff_odd.mpr odd) e.natAbs
  have wide : 1 ≤ k := by
    by_contra! no
    have unit : m = 1 := by change 2 ^ k = 1; rw [show k = 0 by omega, pow_zero]
    omega
  refine ⟨fun one => Split.single (one ▸ split) nod wide, ?_,
    fun three => split.many three⟩
  intro two
  change crossRows M = 2 at two
  rw [two] at hc f
  exact two_cross left right hc f (split.odd cp nod)

theorem laplace_bound_statement : LaplaceBound := laplace_bound

theorem cross_minor_cases_statement : CrossMinorCases := cross_minor_cases

end ConductorDescent
