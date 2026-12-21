module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Statement vocabulary for approximate duality. All logarithms are in bits. -/

public section
noncomputable section

open Classical

namespace ApproximateDuality

open scoped BigOperators
open Classical

/-- Base-two logarithm. Entropy summands at zero have coefficient zero. -/
@[expose] def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- A probability law on a finite space. -/
structure Law (G : Type) [Fintype G] where
  /-- The probability of one outcome. -/
  mass : G → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- Probability assigned to the coset through x. -/
@[expose] def cosetMass (p : Law G) (H : AddSubgroup G) (x : G) : ℝ :=
  ∑ z, if z - x ∈ H then p.mass z else 0

/-- The log size of a subgroup. -/
@[expose] def logSize (H : AddSubgroup G) : ℝ := bits (Nat.card H)

/-- Shannon entropy after projection modulo H. -/
@[expose] def quotientEntropy (p : Law G) (H : AddSubgroup G) : ℝ :=
  -∑ x, p.mass x * bits (cosetMass p H x)

/-- Shannon entropy of a difference of two independent draws. -/
@[expose] def differenceEntropy (p : Law G) : ℝ :=
  -∑ z : G,
    let w := ∑ x, p.mass x * p.mass (x - z)
    w * bits w

/-- Quantitative consequence used from GGMT, uniform in the killing integer. -/
@[expose] def marton : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F],
    (∀ x : F, q • x = 0) → ∀ p : Law F, ∃ H : AddSubgroup F,
      let h := quotientEntropy p ⊥
      let cost := K * (q : ℝ) ^ 3 * (differenceEntropy p - h)
      quotientEntropy p H ≤ cost ∧ logSize H ≤ h + cost

/-- For an equivalence relation this is the entropy of the class of the sampled input. -/
@[expose] def recordEntropy {I : Type} [Fintype I] (p : Law I) (rel : I → I → Prop) : ℝ :=
  -∑ x, p.mass x * bits (∑ y, if rel x y then p.mass y else 0)

/-- Theorem 2.1. Coefficients are fixed within each entropy. -/
@[expose] def compression : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Law (Fin t → F)) (η : ℝ), 0 < η → η ≤ 1 →
    let form (z : Fin t → Fin q) (x : Fin t → F) := ∑ i, (z i).val • x i
    let h := (∑ z : Fin t → Fin q, recordEntropy p (fun x y => form z x = form z y)) /
      ((q : ℝ) ^ t)
    ∃ B : (Fin t → F) → AddSubgroup F,
      (∑ x, p.mass x * logSize (B x)) ≤ (1 + η) * h ∧
      recordEntropy p (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) ≤ C * (q : ℝ) ^ 3 * h / η

/-- Entropy of the image in the quotient for two independent draws. -/
@[expose] def collision (p : Law G) (H : AddSubgroup G) : ℝ :=
  -bits (∑ x, p.mass x * cosetMass p H x)

/-- Law of the sum of independent draws, allowing distinct laws. -/
@[expose] def sumMass {t : ℕ} (p : Fin t → Law G) (z : G) : ℝ :=
  ∑ xs : Fin t → G, if ∑ i, xs i = z then ∏ i, (p i).mass (xs i) else 0

/-- A unit-valued bicharacter separating points of both finite groups. -/
@[expose] def perfect (e : G → D → ℂ) : Prop :=
  (∀ x y, ‖e x y‖ = 1) ∧
  (∀ x x' y, e (x + x') y = e x y * e x' y) ∧
  (∀ x y y', e x (y + y') = e x y * e x y') ∧
  (∀ x, (∀ y, e x y = 1) → x = 0) ∧
  (∀ y, (∀ x, e x y = 1) → y = 0)

/-- Sum of t independent copies of the whole list. -/
@[expose] def repeatedMass {k : ℕ} (p : Fin k → Law G) (t : ℕ) (z : G) : ℝ :=
  ∑ xs : Fin t → G, if ∑ j, xs j = z then ∏ j, sumMass p (xs j) else 0

/-- Theorem 1.5. The lower bound on min-entropy bounds each point mass.
When the coefficient is negative the bound is trivial for every subgroup. -/
@[expose] def repetition : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q k t : ℕ, 2 ≤ q → 1 ≤ k → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Fin k → Law F) (s : ℝ), 1 ≤ s →
    let cost (r : ℝ) (B : AddSubgroup F) := logSize B + r * ∑ i, collision (p i) B
    let a := 1 - C * (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ C * s))
    let d := -bits (∑ z, (repeatedMass p t z) ^ 2)
    (∃ B, ∀ z, repeatedMass p t z ≤ (2 : ℝ) ^ (-(a * cost s B))) ∧
    (∃ z, (2 : ℝ) ^ (-d) ≤ repeatedMass p t z) ∧ (∀ B, d ≤ cost t B)

end ApproximateDuality

/-! # Statements for Section 2 and the signed sums of Section 4

Claims `bsg`, `move`, `reveal`, `common`, `fix`, `iteration`, `signed` and `signs`, stated in
the reviewed vocabulary without proofs.

* A random variable is a function `f` on a finite sample space with law `p`. Its Shannon entropy
  is `recordEntropy p (fun x y => f x = f y)`, and the entropy of its image modulo a subgroup
  `B` is `recordEntropy p (fun x y => f x - f y ∈ B)`. Joint entropies use pairs and triples.
* A conditional law is any law whose masses are prescribed on events of positive probability.
* For a random tuple `Z` with law `p` on `G^t` and coefficients `z : Fin t → Fin q`,
  `T z Z = ∑ i, z_i Z_i`, and `h = E_z H(T_z)` is averaged over the `N = q^t` coefficient
  vectors. Further `j = E_{z,w} I(T_z;T_w)` and `j' = E_{v,z,w} I(T_z;T_w | T_v)`.
* The doubling defect of a law `P` is `Δ(P) = H(X - X') - H(X)`, written
  `differenceEntropy P - quotientEntropy P ⊥` as in `marton`.
-/

namespace ApproximateDuality.Tuple

section
variable {Ω β G : Type} [Fintype Ω] [AddCommGroup G] {t : ℕ}

/-- Probability of the event `L = ℓ`. -/
@[expose] def prob (p : Law Ω) (L : Ω → β) (ℓ : β) : ℝ :=
  ∑ y, if ℓ = L y then p.mass y else 0

/-- Shannon entropy in bits of the random variable `L` on the sample space. -/
@[expose] def ent (p : Law Ω) (L : Ω → β) : ℝ :=
  recordEntropy p (fun x y => L x = L y)

/-- The form `T_z` with coefficient vector `z`. -/
@[expose] def form {q t : ℕ} (z : Fin t → Fin q) (y : Fin t → G) : G := ∑ i, (z i).val • y i

/-- The mean parameter `h = E_z H(T_z)` of a random tuple `Y`. -/
@[expose] def hpar (q : ℕ) (p : Law Ω) (Y : Ω → Fin t → G) : ℝ :=
  (∑ z : Fin t → Fin q, ent p (fun x => form z (Y x))) / (q : ℝ) ^ t

/-- Equality of labels is precisely equality of the chosen forms. Setting the
second coefficient to zero covers a single form. -/
@[expose] def linearLabel (q : ℕ) (Y : Ω → Fin t → G) (L : Ω → β) : Prop :=
  ∃ v z : Fin t → Fin q, ∀ x y, L x = L y ↔
    form v (Y x) = form v (Y y) ∧ form z (Y x) = form z (Y y)

/-- A finite descent. A branch records two linear forms, conditions on their joint
value and continues in the corresponding quotient. The sequence sums the entropy
parameters at each depth, weighted by the probabilities of reaching the nodes. -/
inductive History (q : ℕ) {t : ℕ} {Ω : Type} [Fintype Ω] :
    {G : Type} → [AddCommGroup G] → Law Ω → (Ω → Fin t → G) →
    (Ω → AddSubgroup G) → (Ω → Ω → Prop) → (ℕ → ℝ) → Prop where
  | leaf {G : Type} [AddCommGroup G] (p : Law Ω) (Y : Ω → Fin t → G)
      (hz : hpar q p Y = 0) :
      History q p Y (fun _ => ⊥) (fun _ _ => True) (fun _ => 0)
  | branch {G β : Type} [AddCommGroup G] (p : Law Ω) (Y : Ω → Fin t → G)
      (L : Ω → β) (S : β → AddSubgroup G) (Q : β → Law Ω)
      (B : (l : β) → Ω → AddSubgroup (G ⧸ S l)) (r : β → Ω → Ω → Prop)
      (u : β → ℕ → ℝ) (hl : linearLabel q Y L)
      (hc : ∀ l, 0 < prob p L l → ∀ x, (Q l).mass x =
        if l = L x then p.mass x / prob p L l else 0)
      (ht : ∀ l, (∃ x, p.mass x ≠ 0 ∧ L x = l) →
        History q (Q l) (fun y i => (Y y i : G ⧸ S l)) (B l) (r l) (u l)) :
      History q p Y (fun x => (B (L x) x).comap (QuotientAddGroup.mk' (S (L x))))
        (fun x y => (L x, r (L x) x) = (L y, r (L y) y))
        (fun i => Nat.casesOn i (hpar q p Y) (fun j => ∑ x, p.mass x * u (L x) j))

end

end ApproximateDuality.Tuple
