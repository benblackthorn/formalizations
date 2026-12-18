module

public import ConductorDescent.Statements.EightRows

/-!
# The exceptional lifts at order eight

Normalized ternary pairs form two classes, ordered here by size. The third class
appears over odd alphabets whose order is divisible by fifteen. Projection always
means the primary projection, even when the alphabet order is divisible by nine.
-/

public section

namespace ConductorDescent

/-- The exceptional lifts. The fibres over the two ternary classes have sizes
one and nine. The extra pairs form one class, with both row conductors fifteen. -/
@[expose]
def ExceptionalLifts : Prop :=
  ∃ X Y : Set (CyclicPair 8), TernaryClassesAtEight X Y ∧
    (normalizedPairs 3 (CyclicTime 8)).encard = 384 ∧
    ∀ k : ℕ, 15 ∣ k → Odd k →
      let N := normalizedPairs k (CyclicTime 8)
      let E := N \ normalizedPairs 3 (CyclicTime 8)
      cyclicClasses k 8 = {X, Y, E} ∧ E.encard = 2048 ∧
      (∀ Q ∈ E, rowConductor Q.1 = 15 ∧ rowConductor Q.2 = 15) ∧
      (∀ Q ∈ normalizedPairs 3 (CyclicTime 8), projectAtEight k Q = Q) ∧
      projectAtEight k '' E = Y ∧
      (∀ P ∈ X, {Q ∈ N | projectAtEight k Q = P}.encard = 1) ∧
      (∀ P ∈ Y, {Q ∈ N | projectAtEight k Q = P}.encard = 9)

/-- The three representatives after the exceptional lifts theorem. In each completed
row of the third pair, each occupied residue modulo five occurs at all three lifts.
At each nonidentity lag the corrected list has one copy of every fifteenth root
and one extra copy of every third root. -/
@[expose]
def OrderEightExamples : Prop :=
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let A := eightRow ξ ![0, 5, 5, 5, 0, 10, 10, 10]
    let B := eightRow ξ ![0, 5, 10, 5, 0, 10, 5, 10]
    let C := eightRow ξ ![0, 5, 5, 10, 0, 10, 10, 5]
    let D := eightRow ξ ![1, 5, 11, 6, 14, 10, 4, 9]
    let E := eightRow ξ ![2, 3, 8, 10, 13, 12, 7, 5]
    (∃ X Y : Set (CyclicPair 8), TernaryClassesAtEight X Y ∧ (A, B) ∈ X ∧ (C, C) ∈ Y) ∧
    (∀ k : ℕ, 15 ∣ k → Odd k →
      (D, E) ∈ normalizedPairs k (CyclicTime 8) \ normalizedPairs 3 (CyclicTime 8) ∧
      ∀ j : ℕ, primaryProjection k 3 (ξ ^ j) = ξ ^ ((10 * j) % 15)) ∧
    (∀ j : Fin 15,
      occurrences (completedRow D) (ξ ^ j.val) = (if j.val % 5 ∈ [0, 1, 4] then 1 else 0) ∧
      occurrences (completedRow E) (ξ ^ j.val) = (if j.val % 5 ∈ [0, 2, 3] then 1 else 0)) ∧
    ∀ t : CyclicTime 8, t ≠ 1 → ∀ j : Fin 15,
      occurrences (correctedList D E t) (ξ ^ j.val) = (if j.val % 5 = 0 then 2 else 1)

end ConductorDescent
