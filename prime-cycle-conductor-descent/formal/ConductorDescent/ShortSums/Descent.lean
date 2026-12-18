module

public import ConductorDescent.Statements.TwoCycles
import ConductorDescent.ShortSums.Bags
import ConductorDescent.Boundary.Descent
import Mathlib.Algebra.Group.TypeTags.Finite
import ConductorDescent.Boundary.Energy
import ConductorDescent.Boundary.Normalization
import ConductorDescent.Interval.SignedRows

/-!
# Two completed cycles and four at each lag

One direction starts with partitions on the sites and uses the
abelianization to force descent. The other constructs the partitions
at the least prime, without using solvability.
-/

public section

namespace ConductorDescent

open Boundary ShortSums

universe u

/-- Descent once all cycle lengths agree, even if a smaller prime divides the alphabet. -/
theorem two_cycle_descent :
  ∀ (k r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → Fintype.card G = 2 * r - 1 →
    FeitThompson G →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    SplitsIntoCycles 2 r (completedRow A) → SplitsIntoCycles 2 r (completedRow B) →
    (∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t)) →
      IsRow r A ∧ IsRow r B := by
  classical
  intro k r G _ _ _ ko pp dvd n ft A B hA hB ha hb four
  have low := pp.two_le
  have odd : Odd (Fintype.card G) := ⟨r - 1, by omega⟩
  have : Group.IsSolvable G := ft odd
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have proper := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : Nontrivial (Group.Abelianization G) := QuotientGroup.nontrivial_iff.mpr proper
  have onto : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Group.Abelianization G) := Finite.of_surjective _ onto
  let : Fintype (Group.Abelianization G) := Fintype.ofFinite _
  have first := two_of_split pp hA ha
  have second := two_of_split pp hB hb
  exact descent_from_cycles (Q := Additive (Group.Abelianization G)) ko dvd pp n
    Group.Abelianization.of onto hA hB (sum_of_two pp first) (sum_of_two pp second)
    first second fun t ht => four_of_split pp hA hB (four t ht)

/-- At the boundary, the phases and all the cycle partitions precede descent. -/
theorem boundary_splitting :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → Fintype.card G = 2 * p - 1 →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      rowSum A ≠ 0 ∧ rowSum B ≠ 0 ∧
      ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
        (phase a A, phase b B) ∈ normalizedPairs k G ∧
        SplitsIntoCycles 2 p (completedRow (phase a A)) ∧
        SplitsIntoCycles 2 p (completedRow (phase b B)) ∧
        ∀ t : G, t ≠ 1 →
          SplitsIntoCycles 4 p (correctedList (phase a A) (phase b B) t) := by
  intro k p G _ _ hk ko least n A B pair
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  obtain ⟨hA, hB, lag⟩ := pair
  obtain ⟨⟨a, ⟨ha, sa⟩, _⟩, ⟨b, ⟨hb, sb⟩, _⟩⟩ :=
    normalizing_phases hk ko least n A B hA hB lag
  have ra := phase_row a ha A hA
  have rb := phase_row b hb B hB
  have lags := phase_lags (A := A) (B := B) ko.pos.ne' ha hb lag
  have first := completed_row least pp ko n ra sa
  have second := completed_row least pp ko n rb sb
  refine ⟨?_, ?_, a, b, Interval.unique_phase ha sa, Interval.unique_phase hb sb,
    ⟨⟨ra, rb, lags⟩, sa, sb⟩, split_of_two ko.pos.ne' pp first, split_of_two ko.pos.ne' pp second,
    fun t ht => split_of_four ko.pos.ne' pp
      (corrected_cycles ko least pp n ra rb lags first second t ht)⟩
  · intro e
    simp [rowSum_phase, e] at sa
  · intro e
    simp [rowSum_phase, e] at sb

end ConductorDescent
