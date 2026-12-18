module

public import ConductorDescent.Statements.ConjugateMean
public import ConductorDescent.Statements.CycleTerms
public import ConductorDescent.Statements.ShortSums

/-!
# Two ways of splitting an integer of squared modulus two
-/

public section

namespace ConductorDescent

universe u

/-- In the repeated-prime case the sum is taken over the v coefficients.
At a prime appearing only once use one difference per unordered pair. -/
@[expose]
def CoefficientMeans : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (ι : K →+* ℂ) (v m : ℕ),
    v.Prime → 0 < m → Odd (v * m) →
    ∀ ξ : ℂ, IsPrimitiveRoot ξ (v ^ ((v * m).factorization v)) →
    ∀ b : Fin v → K, (∀ i, ι (b i) ∈ AddSubgroup.closure (roots m)) →
      ‖∑ i, ξ ^ i.val * ι (b i)‖ ^ 2 = 2 →
      (v ∣ m → (∑ i, conjugateMean (b i)) = 2) ∧
      (¬ v ∣ m → (∑ i, ∑ j ∈ Finset.Ioi i, conjugateMean (b i - b j)) = 2 * (v - 1 : ℝ))

/-- The six directed differences of a triple run through the nonzero digits. -/
@[expose]
def AllSix (S : Finset (Fin 7)) : Prop :=
  ∀ j : Fin 7, j ≠ 0 → ∃! p : Fin 7 × Fin 7, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = j

/-- The two possible small alphabets for a sum of squared modulus two. -/
@[expose]
def NormTwoTypes (k : ℕ) (z : ℂ) : Prop :=
  (7 ∣ k ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7), S.card = 3 ∧ AllSix S ∧
    let ω := Boundary.root 7
    (z = a * ∑ j ∈ S, ω ^ j.val ∨ z = a * ∑ j ∈ Sᶜ, ω ^ j.val)) ∨
  (15 ∣ k ∧ ∃ a ∈ roots k, ∃ w ∈ AddSubgroup.closure (roots 15), z = a * w)

/-- A short row with the indicated sum contains the specified letters.
After deleting these occurrences the remaining multiset splits into cycles. -/
@[expose]
def LiteralSevens (G : Type u) [Fintype G] : Prop :=
  1 < Fintype.card G → Fintype.card G ≤ 27 →
    ∀ k : ℕ, 1 < k → k.minFac = 7 → ∀ B : G → ℂ, IsRow k B → ∀ a ∈ roots k,
      ∀ S : Finset (Fin 7), S.card = 3 → AllSix S → ∀ T ∈ ({S, Sᶜ} : Finset (Finset (Fin 7))),
        let D := T.val.map (fun j => a * Boundary.root 7 ^ j.val)
        rowSum B = D.sum → D ≤ Boundary.rowBag B ∧ PrimePartition k (Boundary.rowBag B - D)

/-- If either row sum vanishes, the other has squared modulus two.
A least prime of at least eleven rules out both cases.
For least prime seven we retain the actual letters of a short companion. -/
@[expose]
def VanishingRowTypes : Prop :=
  (∀ k : ℕ, 1 < k → Odd k → ∀ z ∈ AddSubgroup.closure (roots k), ‖z‖ ^ 2 = 2 →
    NormTwoTypes k z) ∧
  (∀ (G : Type u) [Fintype G], LiteralSevens G) ∧
  ∀ (G : Type u) [Group G] [Fintype G] (k : ℕ), 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      (rowSum A = 0 → NormTwoTypes k (rowSum B)) ∧
      (rowSum B = 0 → NormTwoTypes k (rowSum A)) ∧
      (11 ≤ k.minFac → rowSum A ≠ 0 ∧ rowSum B ≠ 0)

end ConductorDescent
