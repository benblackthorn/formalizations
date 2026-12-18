module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.HeightData

/-!
# Rephasings on four cycles for primes below eleven
-/

public section

namespace ConductorDescent

universe u

/-- The first k unmarked cycles have height one. -/
@[expose]
def movingHeights (k : ℕ) : Fin 3 → ℤ := fun i => if i.val < k then 1 else 0

/-- At seven, primitive binary motions fixing pooled lags move equally many cycles in each row. -/
@[expose]
def BinaryShapes : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G], Fintype.card G = 7 →
    ∀ P ∈ normalizedPairs 2 G, ∀ (U : SiteHeights G) (a b : Fin 3 → ℤ),
      CycleHeights 2 P.1 U.1 a → CycleHeights 2 P.2 U.2 b →
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) →
      PreservesPooledLags P U →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ MatchesTriple a (movingHeights k) ∧
        MatchesTriple b (movingHeights k)

/-- The three columns all use the same ordered pair. -/
@[expose]
def BinaryExamples : Prop :=
  let P : OrderedRows (CyclicTime 7) :=
    (fun x => ![-1, -1, 1, 1, -1, 1, -1] x.toAdd,
     fun x => ![-1, -1, 1, -1, 1, 1, -1] x.toAdd)
  let F : Fin 3 → SiteHeights (CyclicTime 7) :=
    ![(fun x => ![0, 0, 0, 1, 1, 0, 0] x.toAdd,
       fun x => ![0, 0, 0, 1, 1, 0, 0] x.toAdd),
      (fun x => ![0, 0, 1, 0, 1, 1, 1] x.toAdd,
       fun x => ![0, 1, 1, 1, 0, 1, 0] x.toAdd),
      (fun x => ![1, 0, 1, 1, 1, 1, 1] x.toAdd,
       fun x => ![1, 1, 1, 1, 1, 1, 0] x.toAdd)]
  P ∈ normalizedPairs 2 (CyclicTime 7) ∧
    ∀ k : Fin 3,
      let a := movingHeights (k.val + 1)
      CycleHeights 2 P.1 (F k).1 a ∧ CycleHeights 2 P.2 (F k).2 a ∧
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → d = 1) ∧ PreservesPooledLags P (F k)

/-- For `p = 3, 5, 7` at order `4p − 1`, preserving pooled lags forces zero cycle heights. -/
@[expose]
def SmallOddRephasing : Prop :=
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → 3 ≤ p → p < 11 → Fintype.card G = 4 * p - 1 →
    ∀ P ∈ normalizedPairs p G, ∀ (U : SiteHeights G) (a b : Fin 3 → ℤ),
      CycleHeights p P.1 U.1 a → CycleHeights p P.2 U.2 b →
      PreservesPooledLags P U → U = 0 ∧ a = 0 ∧ b = 0

end ConductorDescent
