module

public import ConductorDescent.Further.Family.Bound

/-!
# A small alphabet in a family of solutions

Apply the integer height argument to the primary projection. If the
least prime is already large, apply it directly to the original pair.
-/

public section

namespace ConductorDescent

open Further.Family

universe u

/-- For h fixed slots, both prime thresholds come from the Smith bound. -/
theorem primary_family_bound :
  ∀ (k p r h : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → r.Prime → r ∣ k → 1 ≤ h → 1 < Fintype.card G →
    Fintype.card G + 1 = h * r → ∀ P ∈ normalizedPairs k G,
    SplitsIntoCycles h r (completedRow P.1) → SplitsIntoCycles h r (completedRow P.2) →
    (∀ t : G, t ≠ 1 → SplitsIntoCycles (2 * h) r (correctedList P.1 P.2 t)) →
    let π := primaryProjection k r
    let Q := (π ∘ P.1, π ∘ P.2)
    let m := r ^ (1 + Nat.log r (comparisonBound h))
    let limit := if h = 4 then 19 else comparisonBound h
    (∃ R ∈ normalizedPairs k G, R ∈ normalizedPairs m G ∧ InUnitFamily R Q) ∧
    (limit < r → (normalizedPairs r G).Nonempty) ∧
    (limit < p → ∃ R ∈ normalizedPairs r G, InUnitFamily R P) := by
  intro k p r h G _ _ hk odd least rp dvd hh _ _ P pair a b lag π Q m limit
  let : NeZero h := ⟨by omega⟩
  have pos : 0 < k := by omega
  have rows : IsRow k P.1 ∧ IsRow k P.2 := ⟨pair.1.1, pair.1.2.1⟩
  have sp : Partitions h r P := ⟨a, b, lag⟩
  obtain ⟨member, large⟩ := small_member pos odd rp dvd rows sp
  refine ⟨member, large, fun bound => ?_⟩
  obtain ⟨L, size⟩ := dvd
  obtain ⟨g, gd, small, R, pr, family⟩ := reduce rp.one_lt pos size rows sp
  have divides : g ∣ k := size.symm ▸ gd.trans (dvd_mul_left L r)
  have one := small.noPrime odd divides (least ▸ bound)
  exact ⟨R, by simpa only [one, mul_one] using pr, family⟩

end ConductorDescent
