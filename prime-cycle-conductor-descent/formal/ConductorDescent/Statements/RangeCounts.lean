module

public import ConductorDescent.Statements.CrossingRectangles

/-!
# How many cycles a lag can accommodate
-/

public section

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u

open scoped Classical

/-- The common numerical conditions in the larger range. -/
@[expose]
def LargeRange (k p n : ℕ) : Prop :=
  1 < k ∧ p = k.minFac ∧ 11 ≤ p ∧ 1 < n ∧ InPrimaryRange p (n + 1)

/-- Add a one for a negative sum, or put a one aside for a positive sum. -/
@[expose]
def SignedPacking {G : Type u} [Fintype G] (k : ℕ) (A : G → ℂ) (L : List CycleData) : Prop :=
  (rowSum A = -1 ∧ Decomposes k (rowBag (completedRow A)) L) ∨
  (rowSum A = 1 ∧ ∃ X, rowBag A = 1 ::ₘ X ∧ Decomposes k X L)

/-- Signed rows and lag splittings. The variable c is computed in the integers. -/
@[expose]
def RangeSlack : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      let H := Fintype.card G + 1
      let b := H / p
      let d := H % p
      let c := (p : ℤ) - 2 * b * ((b : ℤ) - 1)
      p ≤ H ∧ 2 * H < p ^ 2 ∧ 1 ≤ c ∧ Odd c ∧
      2 * (2 * (b : ℤ) - 1) * d < c * p ∧
      (∃ α ∈ roots k, ∃ L, SignedPacking k (phase α A) L) ∧
      (∃ β ∈ roots k, ∃ L, SignedPacking k (phase β B) L) ∧
      (∃ L, LagLists k A B L) ∧
      ∀ L, LagLists k A B L → ∀ t, t ≠ 1 →
        Even (L t).length ∧ 2 ≤ (L t).length ∧ (L t).length ≤ 2 * b

/-- Count both composite products and copies of one. -/
@[expose]
noncomputable def costly {G : Type u} [Group G] (A : G → ℂ) (S T : Finset G) (t : G) : ℕ :=
  ((directedEdge S T t).filter fun x => ¬ (orderOf (A x / A (x * t))).Prime).card

/-- Each costly product uses a cycle in addition to the two corrections.
The arithmetic bound in the same display is stated separately in CapacityBound. -/
@[expose]
def CrossingCapacity : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (k p : ℕ),
    LargeRange k p (Fintype.card G) → ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ L, LagLists k A B L → ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ S T : Finset G, Disjoint S T → CycleBlock A a S → CycleBlock A b T →
      let H := Fintype.card G + 1
      let m := H / p
      (∀ t, t ≠ 1 → costly A S T t + 2 ≤ (L t).length) ∧
      (∑ t ∈ Finset.univ.erase (1 : G), costly A S T t) ≤ (2 * m - 2) * (H - 2)

/-- In the large-prime range with the required lag decompositions, every signed
packing of the row has a common cycle length. For negative sum this includes
the cycle through the added one. -/
@[expose]
def UniformRowLengths : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B → ∀ L, LagLists k A B L →
    ∀ U, SignedPacking k A U → ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ ∀ c ∈ U, c.1 = r

end ConductorDescent
