module

public import ConductorDescent.Statements.HeightData
import ConductorDescent.Interval.Peak.Primitive
import ConductorDescent.Interval.UnitLag
import ConductorDescent.Interval.Coefficients
import ConductorDescent.Interval.ParityCuts

/-!
# The two moving cycles and the single count test

The necessity argument applies to completed rows partitioned into four
prime cycles each, without assuming a Legendre pair. For a normalized
starting pair the one-difference test under the two-level pattern is
equivalent to the full corrected count test used to enumerate circles.
-/

public section

namespace ConductorDescent

universe u

open ConductorDescent.Interval

/-- For `p ≥ 11` under `FeitThompson G`, jointly primitive heights on four-cycle rows preserve
all pooled lags exactly when `HeightPattern` holds and counts balance at difference one. -/
theorem primitive_patterns :
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → 11 ≤ p → Fintype.card G = 4 * p - 1 → FeitThompson G →
    ∀ (P : OrderedRows G) (U : SiteHeights G) (a b : Fin 3 → ℤ),
      CycleHeights p P.1 U.1 a → CycleHeights p P.2 U.2 b →
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) →
      (PreservesPooledLags P U ↔ HeightPattern a b ∧
        ∀ t : G, t ≠ 1 → ∀ w ∈ roots p, ∀ v ∈ roots p,
          heightCount P U t 1 w = heightCount P U t 1 v) := by
  intro p G _ _ pp lo n ft P U a b l r prim
  constructor
  · intro h
    exact ⟨Peak.primitive pp lo n ft l r prim h, fun _ ht =>
      equal_nonzero pp (letters_of_cycles l) (letters_of_cycles r) h ht one_ne_zero⟩
  rintro ⟨pat, test⟩
  exact preserves_of_one pp.one_lt l r pat test

/-- The defining test in the printed count of circles uses just difference one.
For a normalized pair, the corrected zero coefficient vanishes as well. -/
theorem Interval.success_iff_one {p : ℕ} {G : Type u} [Group G] [Fintype G]
    {P : OrderedRows G} {U : SiteHeights G} {a b : Fin 3 → ℤ}
    (pp : p.Prime) (pair : P ∈ normalizedPairs p G)
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b) (pat : HeightPattern a b) :
    (P, U) ∈ successfulAssignments p G ↔ ∀ t : G, t ≠ 1 → ∀ w ∈ roots p, ∀ v ∈ roots p,
      heightCount P U t 1 w = heightCount P U t 1 v := by
  refine ⟨fun h t ht => h.2.2 t ht 1, fun test => ?_⟩
  exact ⟨pair, ⟨_, _, l, r, pat⟩, (preserves_iff pp pair).mp
    (preserves_of_one pp.one_lt l r pat test)⟩

end ConductorDescent
