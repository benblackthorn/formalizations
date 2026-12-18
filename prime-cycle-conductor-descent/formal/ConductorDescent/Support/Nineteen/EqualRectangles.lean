module

public import ConductorDescent.Support.Nineteen.MarkedSeven
import ConductorDescent.Support.Nineteen.SeventySeven
import ConductorDescent.Support.Nineteen.FifthCapacity
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Support.Nineteen.SignTypes

/-!
# The two comparisons with equal row types
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

/-- The two final rectangle comparisons. In XX the two possibilities for
the marked cycle have different costs. In ZZ either a rectangle lies outside
the subgroup or the absence of fifth components cuts the capacity to 36. -/
theorem equal_mixed_rectangles_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ R, InverseLags k A B R →
    (Mixed k 7 13 B → ∀ a ∈ roots k, ∀ b ∈ roots k,
      rowBag (completedRow A) = cycleBag 7 a + cycleBag 13 b →
      (1 ∈ cycleBag 13 b → 66 ≤ totalNonbase R) ∧
      (1 ∈ cycleBag 7 a → 72 ≤ totalNonbase R)) ∧
    (Mixed k 7 11 A → Mixed k 7 11 B →
      (∀ a ∈ roots k, ∀ b ∈ roots k, rowBag A = {1} + cycleBag 7 a + cycleBag 11 b →
        (a * star b) ^ 77 ≠ 1 → 76 ≤ totalNonbase R) ∧
      (totalNonbase R ≤ 64 →
        ∀ x, primaryProjection k 5 (A x) = 1 ∧ primaryProjection k 5 (B x) = 1) ∧
      ((∀ x, primaryProjection k 5 (A x) = 1 ∧ primaryProjection k 5 (B x) = 1) →
        (∀ t, number 5 (R t) = 0 ∧ nonbase (R t) ≤ 2) ∧ totalNonbase R ≤ 36)) := by
  intro k ho least A B h R lags
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  constructor
  · intro n a ha b hb eq
    have m : Mixed k 7 13 A := ⟨a,ha,b,hb,.inl ⟨rfl,rfl,eq⟩⟩
    obtain ⟨P⟩ := m.divide pair
    obtain ⟨_,_,d,e,_⟩ := P.form.form
    exact ⟨marked_thirteen pair lags ha hb eq d e,
      marked_seven pair lags ha hb eq d e (same_phase pair lags m n hb (.inl eq))⟩
  intro m n
  obtain ⟨P⟩ := m.divide pair
  obtain ⟨_,_,d,e,_⟩ := P.form.form
  exact ⟨fun _ ha _ hb => outside_seventy_seven pair lags d e ha hb,
    fun cap x => ⟨inside_seventy_seven pair lags m n cap x,
      inside_seventy_seven pair.swap lags.swap n m cap x⟩,
    fifth_capacity pair lags m⟩

theorem equal_mixed_rectangles_at_nineteen_statement : EqualMixedRectanglesAtNineteen :=
  equal_mixed_rectangles_at_nineteen

end ConductorDescent.Statements
