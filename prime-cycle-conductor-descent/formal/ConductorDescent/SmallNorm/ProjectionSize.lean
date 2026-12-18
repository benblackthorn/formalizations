module

public import ConductorDescent.SmallNorm.FourPowers
public import ConductorDescent.SmallNorm.Columns

/-!
# Length and norm after taking a prime power

For a vanishing list of odd-order roots of length at most 2q + 2
and an odd prime q, a nonzero sum of qth powers requires q terms
or at least q + 3. Only length 2q permits norm greater than q. These estimates
are preserved on recombining independent vanishing slices.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {q k : ℕ} {X Y : Multiset ℂ}

/-- Length and projection bounds for a short vanishing list. -/
structure ProjectionSize (q : ℕ) (X : Multiset ℂ) : Prop where
  gap : X.card = 0 ∨ 3 ≤ X.card
  start : (X.map (· ^ q)).sum ≠ 0 → X.card = q ∨ q + 3 ≤ X.card
  bound : X.card ≠ 2 * q → ‖(X.map (· ^ q)).sum‖ ≤ (q : ℝ)

theorem ProjectionSize.add (left : ProjectionSize q X) (right : ProjectionSize q Y)
    (small : (X + Y).card ≤ 2 * q + 2) : ProjectionSize q (X + Y) := by
  have l := left.gap
  have r := right.gap
  rw [Multiset.card_add] at small
  refine ⟨by rw [Multiset.card_add]; omega, ?_, ?_⟩
  · rw [Multiset.map_add, Multiset.sum_add, Multiset.card_add]
    intro ne
    by_cases first : (X.map (· ^ q)).sum = 0
    · rw [first, zero_add] at ne
      have := right.start ne
      omega
    have := left.start first
    omega
  intro other
  rw [Multiset.card_add] at other
  have capX := left.bound (by omega)
  have capY := right.bound (by omega)
  rw [Multiset.map_add, Multiset.sum_add]
  by_cases first : (X.map (· ^ q)).sum = 0
  · rwa [first, zero_add]
  by_cases second : (Y.map (· ^ q)).sum = 0
  · rwa [second, add_zero]
  have := left.start first
  have := right.start second
  omega

theorem scaled_projection (a : ℂ) (X : Multiset ℂ) (q : ℕ) :
    ((X.map fun z => a * z).map (· ^ q)).sum = a ^ q * (X.map (· ^ q)).sum := by
  rw [Multiset.map_map, ← scale_sum, Multiset.map_map]
  simp only [Function.comp_def, mul_pow]

theorem ProjectionSize.scale (h : ProjectionSize q X) {a : ℂ} (na : ‖a‖ = 1) :
    ProjectionSize q (X.map fun z => a * z) := by
  refine ⟨by rw [Multiset.card_map]; exact h.gap, ?_, ?_⟩
  · rw [scaled_projection, Multiset.card_map]
    exact fun ne => h.start (right_ne_zero_of_mul ne)
  rw [scaled_projection, Multiset.card_map, norm_mul, norm_pow, na, one_pow, one_mul]
  exact h.bound

theorem projection_union {I : Type*} (S : Finset I) (F : I → Multiset ℂ)
    (each : ∀ i, ProjectionSize q (F i))
    (small : (∑ i ∈ S, F i).card ≤ 2 * q + 2) :
    ProjectionSize q (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨.inl rfl, by simp, by simp⟩
  | insert i S hi ih =>
    rw [sum_insert hi] at small ⊢
    exact (each i).add (ih (by rw [Multiset.card_add] at small; omega)) small

theorem projection_wave {η : ℂ} (letter : η ∈ roots q) {F : Fin q → Multiset ℂ}
    (parts : X = columns η F) {v : ℂ} (same : ∀ i, ((F i).map (· ^ q)).sum = v) :
    (X.map (· ^ q)).sum = (q : ℂ) * v := by
  let P : Multiset ℂ →+ ℂ :=
    ⟨⟨fun W => (W.map (· ^ q)).sum, by simp⟩, by simp⟩
  change P X = _
  rw [parts, columns, map_sum]
  have eq (i : Fin q) : P ((F i).map fun z => η ^ i.val * z) = v := by
    change (((F i).map fun z => η ^ i.val * z).map (· ^ q)).sum = v
    rw [scaled_projection, same, show (η ^ i.val) ^ q = 1 from letter_pow letter, one_mul]
  simp only [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end ConductorDescent.SmallNorm
