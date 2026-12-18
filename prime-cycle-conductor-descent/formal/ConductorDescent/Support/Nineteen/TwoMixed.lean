module

public import ConductorDescent.Support.Nineteen.CommonCounts
import ConductorDescent.Support.Nineteen.CommonBase
import ConductorDescent.Support.Nineteen.PhaseSigns
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Support.Nineteen.SignTypes
import Mathlib.Tactic.Linarith

/-!
# Comparing the two forced long primes
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

/-- Distinct long primes require both eleven and thirteen at every nonidentity lag.
With a common long prime all its cycles are base. The projected phases
determine the totals and capacities in the printed four-column table. -/
theorem two_mixed_capacities_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s r u, Mixed k q s A → Mixed k r u B → ∀ R, InverseLags k A B R →
    (s ≠ u → (∀ t : Time, t ≠ 1 → 1 ≤ number 11 (R t) ∧ 1 ≤ number 13 (R t)) ∧
      totalNonbase R ≤ 36) ∧
    (s = u → (∀ t, ∀ c ∈ R t, c.1 = s → Base c) ∧
      (∃ η θ, Collapsed k s A η ∧ Collapsed k s B θ ∧
        (totalLengthCount s R : ℝ) =
          2 * (s : ℝ) + 2 * (rowSum A * η + rowSum B * θ).re ∧
        (rowSum A = rowSum B → η = 1 ∧ θ = 1) ∧
        (rowSum A ≠ rowSum B → (rowSum A * η + rowSum B * θ).re = 0)) ∧
      CommonCounts q r s R) := by
  intro k ho least A B h q s r u a b R lags
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  refine ⟨distinct_forced pair lags a b,?_⟩
  rintro rfl
  let : NeZero k := ⟨pair.hk⟩
  have all := base_long pair lags a b
  obtain ⟨P⟩ := a.divide pair
  obtain ⟨_,_,_,ds,_⟩ := P.form.form
  obtain ⟨_,η,ha⟩ := a.data pair
  obtain ⟨_,θ,hb⟩ := b.data pair.swap
  have x := a.signed pair
  have y := b.signed pair.swap
  have e := two_phases pair lags P.form.right ds x ha y hb
  rw [all_base_sum pair lags all] at e
  have exactSigns := even_correction least x y ha.1 hb.1 (even_count lags s) e
  obtain ⟨same,diff⟩ := corrected_signs ho x y ha.1 hb.1 exactSigns
  have count : (totalLengthCount s R : ℝ) =
      2 * (s : ℝ) + 2 * (rowSum A * η + rowSum B * θ).re := by
    rw [add_assoc] at e
    have re := congrArg Complex.re e
    rw [Complex.natCast_re,Complex.add_re,
      show ((2 : ℂ) * s).re = 2 * (s : ℝ) by simp,twice_real x y] at re
    exact re
  have zero (ne : rowSum A ≠ rowSum B) : (rowSum A * η + rowSum B * θ).re = 0 := by
    have re := twice_real x y η θ
    rw [diff ne,Complex.zero_re] at re
    linarith
  exact ⟨all,⟨η,θ,ha,hb,count,same,zero⟩,common_total pair lags a b count same zero⟩

theorem two_mixed_capacities_at_nineteen_statement : TwoMixedCapacitiesAtNineteen :=
  two_mixed_capacities_at_nineteen

end ConductorDescent.Statements
