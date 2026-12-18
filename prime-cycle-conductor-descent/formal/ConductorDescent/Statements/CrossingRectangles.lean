module

public import ConductorDescent.Statements.CycleLists

/-!
# Ratios of letters from two blocks
-/

public section

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u v

open scoped Classical

/-- A block may be any nonempty part of one cycle. -/
@[expose]
def CycleBlock {G : Type u} (A : G → ℂ) (q : ℕ) (S : Finset G) : Prop :=
  S.Nonempty ∧ Set.InjOn A ↑S ∧ ∀ x ∈ S, ∀ y ∈ S, A x ^ q = A y ^ q

/-- Ordered products with the first block in the numerator. -/
@[expose]
noncomputable def ratioList (S T : Finset ℂ) : Multiset ℂ :=
  (S ×ˢ T).val.map (fun xy => xy.1 / xy.2)

/-- An entry has strictly composite order. -/
@[expose]
def compositeOrder (z : ℂ) : Prop := 1 < orderOf z ∧ ¬ (orderOf z).Prime

/-- The rectangle bound and the two prime-order bounds. -/
@[expose]
def RectangleOrders : Prop :=
  ∀ k a b : ℕ, 1 < k → Odd k → a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ S T : Finset ℂ, CycleBlock id a S → CycleBlock id b T →
      (∀ z ∈ S, z ∈ roots k) → (∀ z ∈ T, z ∈ roots k) →
      let R := ratioList S T
      let P := (R.filter fun z => (orderOf z).Prime).card
      R.Nodup ∧ (∀ x ∈ R, ∀ y ∈ R, x ^ (a * b) = y ^ (a * b)) ∧
      (S.card - 1) * (T.card - 1) ≤ (R.filter compositeOrder).card ∧
      (2 ≤ S.card → 2 ≤ T.card →
        P ≤ S.card + T.card - 2 ∧ (Disjoint S T → P ≤ max S.card T.card)) ∧
      ((∃ z ∈ R, z ^ (a * b) ≠ 1) → P ≤ 1)

/-- Equality concerns the number of products of composite order. -/
@[expose]
def SharpRectangle : Prop :=
  ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ∀ ξ ∈ roots a, ξ ≠ 1 →
    ∃ S T : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ roots a ∧ z ≠ 1) ∧
      (∀ z, z ∈ T ↔ ∃ w ∈ roots b, z = ξ * w) ∧
      ((ratioList S T).filter compositeOrder).card = (a - 2) * (b - 1)

/-- A single orientation at a lag. -/
@[expose]
noncomputable def directedEdge {G : Type u} [Group G] (S T : Finset G) (t : G) : Finset G :=
  S.filter fun x => x * t ∈ T

/-- At any fixed lag two distinct crossings have quotient of order ab.
The total number of nonbase cycles at nonidentity lags bounds the number
of products of composite order in this orientation. -/
@[expose]
def CrossingCost : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G], ∀ k a b : ℕ,
    1 < k → Odd k → a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ S T : Finset G, Disjoint S T → CycleBlock A a S → CycleBlock A b T →
      (∀ t : G, ∀ x ∈ directedEdge S T t, ∀ y ∈ directedEdge S T t, x ≠ y →
        orderOf ((A x / A (x * t)) / (A y / A (y * t))) = a * b) ∧
      ∀ L, LagLists k A B L →
        ((ratioList (S.image A) (T.image A)).filter compositeOrder).card ≤
          ∑ t ∈ Finset.univ.erase (1 : G),
            ((L t).filter fun c => decide (1 ∉ cycleBag c.1 c.2)).length

/-- The identity and all ratios taken within either list of labels. -/
@[expose]
def labelRatios {Q : Type v} [Group Q] {u v : ℕ} (f : Fin u → Q) (g : Fin v → Q) : Set Q :=
  {z | z = 1 ∨ (∃ i j, f i / f j = z) ∨ ∃ i j, g i / g j = z}

/-- In a quotient the label count uses ordered pairs of distinct blocks.
Counts for an edge use all ordered pairs of its sites. -/
@[expose]
def EdgeBounds : Prop :=
  (∀ (Q : Type v) [Group Q] (u v : ℕ) (f : Fin u → Q) (g : Fin v → Q),
    (labelRatios f g).encard ≤ ↑(1 + u * (u - 1) + v * (v - 1))) ∧
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (S T : Finset G), Disjoint S T →
    (∑ t ∈ Finset.univ.erase (1 : G), (directedEdge S T t).card) = S.card * T.card ∧
    ∀ t, (directedEdge S T t).card ≤ min S.card T.card

end ConductorDescent
