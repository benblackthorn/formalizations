module

public import ConductorDescent.Statements.CycleTerms
public import ConductorDescent.Statements.OnePrime

/-!
# Rotated cycles and their multiplicities
-/

public section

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
@[expose]
def BaseCycles : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → ∀ (X : Multiset ℂ) (L : List CycleData), Decomposes k X L →
    X.count 1 = (L.filter fun c => decide (1 ∈ cycleBag c.1 c.2)).length ∧
    ∀ c ∈ L, (cycleBag c.1 c.2).count 1 ≤ 1 ∧
      (1 ∉ cycleBag c.1 c.2 →
        c.1 ≤ ((cycleBag c.1 c.2).filter fun z => 1 < orderOf z ∧ ¬ (orderOf z).Prime).card + 1)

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
@[expose]
def DeletionEnergy : Prop :=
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
          ∀ t ∈ η, imagesAt k q (M t⁻¹) = (imagesAt k q (M t)).map star)

end ConductorDescent
