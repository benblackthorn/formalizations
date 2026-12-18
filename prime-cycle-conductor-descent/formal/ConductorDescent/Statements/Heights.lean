module

public import ConductorDescent.Statements.HeightData

/-!
# Primitive rephasings and the sufficient height test
-/

public section

namespace ConductorDescent

universe u

/-- For `p ≥ 11` under `FeitThompson G`, jointly primitive heights on four-cycle rows preserve
all pooled lags exactly when `HeightPattern` holds and counts balance at difference one. -/
@[expose]
def PrimitivePatterns : Prop :=
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → 11 ≤ p → Fintype.card G = 4 * p - 1 → FeitThompson G →
    ∀ (P : OrderedRows G) (U : SiteHeights G) (a b : Fin 3 → ℤ),
      CycleHeights p P.1 U.1 a → CycleHeights p P.2 U.2 b →
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) →
      (PreservesPooledLags P U ↔ HeightPattern a b ∧
        ∀ t : G, t ≠ 1 → ∀ w ∈ roots p, ∀ v ∈ roots p,
          heightCount P U t 1 w = heightCount P U t 1 v)

/-- Equal counts at each difference suffice, with no restriction on the heights. -/
@[expose]
def CircleTest : Prop :=
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < p → Fintype.card G = 4 * p - 1 →
    ∀ (P : OrderedRows G) (U : SiteHeights G),
    (P, U) ∈ testedAssignments p G (fun _ _ => True) →
      PreservesPooledLags P U ∧ ∀ z : ℂ, ‖z‖ = 1 →
        rowSum (rephase P U z).1 = rowSum P.1 ∧ rowSum (rephase P U z).2 = rowSum P.2

end ConductorDescent
