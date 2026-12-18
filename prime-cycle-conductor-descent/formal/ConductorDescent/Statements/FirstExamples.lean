module

public import ConductorDescent.Statements.PhaseFibre
public import ConductorDescent.Statements.TwoCycles

/-!
# A missing letter, two tests on five sites and the count on eight
-/

public section

namespace ConductorDescent

/-- All products of a nonidentity third root and a nonidentity fifth root. -/
@[expose]
def ProductLetters (z : ℂ) : Prop :=
  ∃ u ∈ roots 3, u ≠ 1 ∧ ∃ v ∈ roots 5, v ≠ 1 ∧ z = u * v

/-- The eight products realize equality in the missing-letter bound at order 15. -/
@[expose]
def SharpShortage : Prop :=
  ∃ Y : Finset ℂ, (∀ z, z ∈ Y ↔ ProductLetters z) ∧
    (∀ z ∈ Y, z ∈ roots 15) ∧ (1 : ℂ) ∉ Y ∧ (∑ z ∈ Y, z) = 1 ∧
    Y.card = 8 ∧ Y.card = (3 - 1) * (5 - 1)

/-- Encode the specified exponents in the order of the five sites. -/
@[expose]
noncomputable def rowOfFive (ξ : ℂ) (e : Fin 5 → ℕ) (i : CyclicTime 5) : ℂ := ξ ^ e i.toAdd

/-- The overlaps alone do not detect the failure at the second lag. -/
@[expose]
def ExampleLagsAtFive : Prop :=
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let A := rowOfFive ξ ![5, 1, 6, 11, 10]
    let B := rowOfFive ξ ![5, 6, 10, 1, 11]
    let t := (Multiplicative.ofAdd 1 : CyclicTime 5)
    let L := correctedList A B t
    let M := correctedList A B (t * t)
    IsRow 15 A ∧ IsRow 15 B ∧ rowSum A = -1 ∧ rowSum B = -1 ∧
    (∀ i, A i ^ 3 ≠ 1 ↔ i.toAdd ∈ ({1, 2, 3} : Finset (ZMod 5))) ∧
    (∀ i, B i ^ 3 ≠ 1 ↔ i.toAdd ∈ ({1, 3, 4} : Finset (ZMod 5))) ∧
    (∀ s : CyclicTime 5, s ≠ 1 → outsideOverlap 3 A s + outsideOverlap 3 B s = 3) ∧
    SplitsIntoCycles 4 3 L ∧
    (∀ j : Fin 15, occurrences L (ξ ^ j.val) =
      if j.val % 5 = 0 then 2 else if j.val % 5 ∈ [1, 4] then 1 else 0) ∧
    0 < occurrences M (ξ ^ 6) ∧ 0 < occurrences M (ξ ^ 11) ∧
    occurrences M ξ = 0 ∧ ¬ SplitsIntoCycles 4 3 M

/-- Ordered counts before and after restriction to normalized ternary pairs. -/
@[expose]
def OrderedAtEight : Prop :=
  let T := normalizedPairs 3 (CyclicTime 8)
  let N := normalizedPairs 15 (CyclicTime 8)
  T.encard = 384 ∧ N.encard = 2432 ∧
    (legendrePairs 15 (CyclicTime 8)).encard = 547200 ∧
    (⋃ P ∈ T, normalizationFibre 15 P).encard = 86400

end ConductorDescent
