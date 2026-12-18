module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cycle counts and products from different blocks
-/

public section

namespace ConductorDescent

universe u

variable {G : Type u}

/-- The alphabet `μₖ` of complex `k`th roots of unity. -/
@[expose]
def roots (k : ℕ) : Set ℂ := {z | z ^ k = 1}

/-- A row over `μₖ` takes all its values in that alphabet. -/
@[expose]
def IsRow (k : ℕ) (W : G → ℂ) : Prop := ∀ x, W x ∈ roots k

/-- The sum of the entries of a row. -/
@[expose]
noncomputable def rowSum [Fintype G] (W : G → ℂ) : ℂ := ∑ x, W x

end ConductorDescent

namespace ConductorDescent.Boundary

universe u

/-- The standard generator of `μₖ` for positive `k`. -/
@[expose]
noncomputable def root (k : ℕ) : ℂ := Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I / (k : ℂ))

/-- The multiset of entries, retaining every repetition. -/
@[expose]
noncomputable def rowBag {I : Type u} [Fintype I] (A : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map A

/-- The `q`th roots translated by the multiplier `θ`. -/
@[expose]
noncomputable def cycleBag (q : ℕ) (θ : ℂ) : Multiset ℂ :=
  rowBag (fun i : Fin q => θ * root q ^ i.val)

end ConductorDescent.Boundary

namespace ConductorDescent

universe u

/-- Adjoin one occurrence of `1` to the row, at the new index `none`. -/
@[expose]
def completedRow {G : Type u} (W : G → ℂ) : Option G → ℂ :=
  fun x => x.elim 1 W

/-- Pool the two rows' products at right lag `t`, adjoining two occurrences of `1`. -/
@[expose]
def correctedList {G : Type u} [Group G] (A B : G → ℂ) (t : G) :
    Option G ⊕ Option G → ℂ :=
  Sum.elim (completedRow fun x => A x * star (A (x * t)))
    (completedRow fun x => B x * star (B (x * t)))

end ConductorDescent

namespace ConductorDescent

universe u

/-- For a prime divisor `r` of a positive `k`, project onto the roots of
`r`-power order. The exponent is zero modulo `b` and one modulo `d`. -/
@[expose]
noncomputable def primaryProjection (k r : ℕ) (z : ℂ) : ℂ :=
  let d := r ^ k.factorization r
  let b := k / d
  z ^ (b * ((b : ZMod d)⁻¹).val)

end ConductorDescent

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u

open scoped Classical

/-- The first coordinate is the length, the second is a root on the cycle. -/
abbrev CycleData := ℕ × ℂ

/-- A list of prime cycles covering the given multiset, with repetitions. -/
@[expose]
def Decomposes (k : ℕ) (X : Multiset ℂ) (L : List CycleData) : Prop :=
  (∀ c ∈ L, c.1.Prime ∧ c.1 ∣ k ∧ c.2 ∈ roots k) ∧ X = (L.map fun c => cycleBag c.1 c.2).sum

/-- One occurrence of 1 per base cycle. Other cycles have at most one
prime-order term. Their remaining terms have composite order. -/
theorem base_cycles :
  ∀ k : ℕ, 1 < k → Odd k → ∀ (X : Multiset ℂ) (L : List CycleData), Decomposes k X L →
    X.count 1 = (L.filter fun c => decide (1 ∈ cycleBag c.1 c.2)).length ∧
    ∀ c ∈ L, (cycleBag c.1 c.2).count 1 ≤ 1 ∧
      (1 ∉ cycleBag c.1 c.2 →
        c.1 ≤ ((cycleBag c.1 c.2).filter fun z => 1 < orderOf z ∧ ¬ (orderOf z).Prime).card + 1)
  := by
  sorry

/-- The projection that forgets only the q-primary component of a letter. -/
@[expose]
noncomputable def deletePrimary (k q : ℕ) (z : ℂ) : ℂ := z * star (primaryProjection k q z)

/-- One projected letter per q-cycle. -/
@[expose]
noncomputable def imagesAt (k q : ℕ) (L : List CycleData) : Multiset ℂ :=
  ((L.filter fun c => c.1 == q).map fun c => deletePrimary k q c.2 : List ℂ)

/-- Corrected lags are partitioned separately. The two added ones are included. -/
@[expose]
def LagLists {G : Type u} [Group G] [Fintype G] (k : ℕ) (A B : G → ℂ)
    (L : G → List CycleData) : Prop :=
  ∀ t : G, t ≠ 1 → Decomposes k (rowBag (correctedList A B t)) (L t)

/-- Energy after removing one primary component, with a choice of paired
summands at odd time order. -/
theorem deletion_energy :
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (k q : ℕ),
    1 < k → Odd k → q.Prime → q ∣ k → ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ L, LagLists k A B L →
      let f := deletePrimary k q
      let η := Finset.univ.erase (1 : G)
      (∀ t ∈ η, ∀ c ∈ L t, c.1 = q → ∀ z ∈ cycleBag c.1 c.2, f z = f c.2) ∧
      ((‖rowSum (f ∘ A)‖ ^ 2 + ‖rowSum (f ∘ B)‖ ^ 2 : ℝ) : ℂ) =
        2 + q * ∑ t ∈ η, (imagesAt k q (L t)).sum ∧
      (Odd (Fintype.card G) →
        ∃ M, LagLists k A B M ∧ Even (∑ t ∈ η, (imagesAt k q (M t)).card) ∧
          ∀ t ∈ η, imagesAt k q (M t⁻¹) = (imagesAt k q (M t)).map star) := by
  sorry

end ConductorDescent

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
theorem rectangle_orders :
  ∀ k a b : ℕ, 1 < k → Odd k → a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ S T : Finset ℂ, CycleBlock id a S → CycleBlock id b T →
      (∀ z ∈ S, z ∈ roots k) → (∀ z ∈ T, z ∈ roots k) →
      let R := ratioList S T
      let P := (R.filter fun z => (orderOf z).Prime).card
      R.Nodup ∧ (∀ x ∈ R, ∀ y ∈ R, x ^ (a * b) = y ^ (a * b)) ∧
      (S.card - 1) * (T.card - 1) ≤ (R.filter compositeOrder).card ∧
      (2 ≤ S.card → 2 ≤ T.card →
        P ≤ S.card + T.card - 2 ∧ (Disjoint S T → P ≤ max S.card T.card)) ∧
      ((∃ z ∈ R, z ^ (a * b) ≠ 1) → P ≤ 1) := by
  sorry

/-- Equality concerns the number of products of composite order. -/
theorem sharp_rectangle :
  ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ∀ ξ ∈ roots a, ξ ≠ 1 →
    ∃ S T : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ roots a ∧ z ≠ 1) ∧
      (∀ z, z ∈ T ↔ ∃ w ∈ roots b, z = ξ * w) ∧
      ((ratioList S T).filter compositeOrder).card = (a - 2) * (b - 1) := by
  sorry

/-- A single orientation at a lag. -/
@[expose]
noncomputable def directedEdge {G : Type u} [Group G] (S T : Finset G) (t : G) : Finset G :=
  S.filter fun x => x * t ∈ T

/-- At any fixed lag two distinct crossings have quotient of order ab.
The total number of nonbase cycles at nonidentity lags bounds the number
of products of composite order in this orientation. -/
theorem crossing_cost :
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G], ∀ k a b : ℕ,
    1 < k → Odd k → a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ S T : Finset G, Disjoint S T → CycleBlock A a S → CycleBlock A b T →
      (∀ t : G, ∀ x ∈ directedEdge S T t, ∀ y ∈ directedEdge S T t, x ≠ y →
        orderOf ((A x / A (x * t)) / (A y / A (y * t))) = a * b) ∧
      ∀ L, LagLists k A B L →
        ((ratioList (S.image A) (T.image A)).filter compositeOrder).card ≤
          ∑ t ∈ Finset.univ.erase (1 : G),
            ((L t).filter fun c => decide (1 ∉ cycleBag c.1 c.2)).length := by
  sorry

/-- The identity and all ratios taken within either list of labels. -/
@[expose]
def labelRatios {Q : Type v} [Group Q] {u v : ℕ} (f : Fin u → Q) (g : Fin v → Q) : Set Q :=
  {z | z = 1 ∨ (∃ i j, f i / f j = z) ∨ ∃ i j, g i / g j = z}

/-- In a quotient the label count uses ordered pairs of distinct blocks.
Counts for an edge use all ordered pairs of its sites. -/
theorem edge_bounds :
  (∀ (Q : Type v) [Group Q] (u v : ℕ) (f : Fin u → Q) (g : Fin v → Q),
    (labelRatios f g).encard ≤ ↑(1 + u * (u - 1) + v * (v - 1))) ∧
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (S T : Finset G), Disjoint S T →
    (∑ t ∈ Finset.univ.erase (1 : G), (directedEdge S T t).card) = S.card * T.card ∧
    ∀ t, (directedEdge S T t).card ≤ min S.card T.card := by
  sorry

end ConductorDescent
