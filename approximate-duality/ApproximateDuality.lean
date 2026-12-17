module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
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

/-- Theorem 1.4, both directions of the minimum formula. -/
@[expose] def mixing : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ p : Fin t → Law F,
    let d := -bits (∑ z, (sumMass p z) ^ 2)
    let cost (B : AddSubgroup F) := logSize B + ∑ j, collision (p j) B
    (∀ B, d ≤ cost B) ∧ ∃ B, cost B ≤ C * (q : ℝ) ^ 4 * d

/-- The last assertion of Theorem 1.4, for equal laws. -/
@[expose] def growth : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Law F) (k D : ℝ), 0 < k → 0 < D →
    (∀ H : AddSubgroup F, logSize H ≤ D → k ≤ collision p H) →
    min D (t * k) / (C * (q : ℝ) ^ 4) ≤
      -bits (∑ z, (sumMass (fun _ : Fin t => p) z) ^ 2)

/-- A unit-valued bicharacter separating points of both finite groups. -/
@[expose] def perfect (e : G → D → ℂ) : Prop :=
  (∀ x y, ‖e x y‖ = 1) ∧
  (∀ x x' y, e (x + x') y = e x y * e x' y) ∧
  (∀ x y y', e x (y + y') = e x y * e x y') ∧
  (∀ x, (∀ y, e x y = 1) → x = 0) ∧
  (∀ y, (∀ x, e x y = 1) → y = 0)

/-- A product of two cosets with the given lower bound on each mass. -/
@[expose] def rectangle {A : Type} (p : Law G) (r : Law D) (e : G → D → A) (loss : ℝ) : Prop :=
  ∃ (H : AddSubgroup G) (K : AddSubgroup D) (x : G) (y : D),
    (2 : ℝ) ^ (-loss) ≤ cosetMass p H x ∧ (2 : ℝ) ^ (-loss) ≤ cosetMass r K y ∧
    ∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y

/-- Theorem 1.2. The exponent is uniform in the killing integer q. -/
@[expose] def duality : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h → h ≤ n →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤
        ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h))

/-- The ordinary dot product modulo m. -/
@[expose] def dot {n m : ℕ} (x y : Fin n → ZMod m) : ZMod m := ∑ i, x i * y i

/-- Theorem 1.1. The cosets are affine subspaces over the binary field. -/
@[expose] def binary : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (p r : Law (Fin n → ZMod 2)) (h : ℝ),
    1 ≤ n → 0 ≤ h → h ≤ n →
    (2 : ℝ) ^ (-h) ≤
      |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| →
    rectangle p r dot (C * Real.sqrt (n * h))

/-- Theorem 1.3. The exponent is uniform in the modulus. -/
@[expose] def matching : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m d N : ℕ, 2 ≤ m → 1 ≤ d →
    ∀ u v : Fin N → Fin d → ZMod m,
    (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
    (N : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ C * Real.sqrt d)

/-- Theorem 7.1. Rank is taken over the rationals. -/
@[expose] def integerLift : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (I J : Type) [Fintype I] [Fintype J] (p : Law I) (r : Law J)
      (M : Matrix I J ℤ) (u : ℝ), 0 < u →
    (∀ (f : I → ℂ) (g : J → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j *
        (if M i j % 2 = 0 then 1 else -1)‖ ≤ (2 : ℝ) ^ (-u)) →
    (∃ (s : I → ℤ) (t : J → ℤ),
      ρ ≤ ∑ i, ∑ j, if M i j = s i + t j then p.mass i * r.mass j else 0) →
    c * u ^ 2 ≤ ((M.map (fun a => (a : ℚ))).rank : ℝ)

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

/-! # Statements: points, sets and matching families

Proof-free statements of five claims made in Section 1 of the manuscript, after the binary
estimate `binary` and the matching estimate `matching`. Each definition states one claim of
`claims.json` with all of its clauses.

* `points` (claim `points`): a most likely point costs at most `n` bits, and at bias one the
  full supports lose nothing.
* `sets` (claim `sets`): the set form of `binary`, the conjecture of Ben-Sasson and Ron-Zewi,
  at every bias `2^(-h)` with `h ≥ 0`.
* `trivialMatching` (claim `trivial-matching`): distinct left vectors give `log N ≤ d log m`.
* `matchingCrossover` (claim `matching-crossover`): `m^C √d < d log m` above the crossover.
* `fixed` (claim `fixed`): the empty list, fixed moduli and moduli `m = d^o(1)`.

All logarithms are `bits`, in base two. The proof of `sets` uses `binary`. The two nonempty
clauses of `fixed` use `matching`. -/

namespace ApproximateDuality.Families

/-- Claim `points`. Let `X, Y` be independent random vectors in `F₂ⁿ` with laws `p, r`.

* For `h` above `n`: a most likely point exists on each side, and every most likely point
  keeps mass at least `2^(-n)`. The product of two points is a constant rectangle, so taking
  a most likely point on each side costs at most `n` bits. For every `h ≥ n` this is within
  the loss `√(nh) ≥ n`, at any bias.
* At `h = 0`, that is at absolute bias `2^(-0) = 1`: the full supports suffice. The inner
  product is constant on the product of the supports, and affine subspaces carrying all of
  the mass (loss `0`) have constant inner product. -/
@[expose] def points : Prop :=
  ∀ (n : ℕ) (p r : Law (Fin n → ZMod 2)),
    ((∃ x : Fin n → ZMod 2, ∀ x', p.mass x' ≤ p.mass x) ∧
      (∃ y : Fin n → ZMod 2, ∀ y', r.mass y' ≤ r.mass y) ∧
      (∀ x y : Fin n → ZMod 2, (∀ x', p.mass x' ≤ p.mass x) → (∀ y', r.mass y' ≤ r.mass y) →
        (2 : ℝ) ^ (-(n : ℝ)) ≤ p.mass x ∧ (2 : ℝ) ^ (-(n : ℝ)) ≤ r.mass y) ∧
      ∀ h : ℝ, (n : ℝ) ≤ h → rectangle p r dot (Real.sqrt (n * h))) ∧
    (1 ≤ |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| →
      (∃ c : ZMod 2, ∀ x y, 0 < p.mass x → 0 < r.mass y → dot x y = c) ∧
        rectangle p r dot 0)

/-- Claim `sets`, the relative size bound of the Ben-Sasson–Ron-Zewi conjecture. Take
nonempty sets `S, T ⊆ F₂ⁿ`, `n ≥ 1`, whose inner product has relative bias
`|∑_{x ∈ S, y ∈ T} (-1)^(x·y)| / (|S| |T|)` at least `2^(-h)`. Every `h ≥ 0` is allowed, so the
bias may be perfect (`h = 0`) or arbitrarily small and positive. Then affine subspaces
`x + H`, `y + K` carry a constant inner product and their intersections with `S` and `T` keep
at least a `2^(-C√(nh))` fraction of each set, for an absolute `C ≥ 1`. -/
@[expose] def sets : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (S T : Finset (Fin n → ZMod 2)) (h : ℝ), 1 ≤ n → S.Nonempty → T.Nonempty →
    0 ≤ h →
    (2 : ℝ) ^ (-h) ≤
      |∑ x ∈ S, ∑ y ∈ T, (if dot x y = 0 then (1 : ℝ) else -1)| / (S.card * T.card) →
    ∃ (H K : AddSubgroup (Fin n → ZMod 2)) (x y : Fin n → ZMod 2),
      (2 : ℝ) ^ (-(C * Real.sqrt (n * h))) ≤
        ((S.filter (fun z => z - x ∈ H)).card : ℝ) / S.card ∧
      (2 : ℝ) ^ (-(C * Real.sqrt (n * h))) ≤
        ((T.filter (fun w => w - y ∈ K)).card : ℝ) / T.card ∧
      ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y

/-- Claim `trivial-matching`. In a nonempty matching vector family `(u i, v i)`, `i < N`,
modulo `m ≥ 2` in dimension `d`, the left vectors `u i` are distinct, so the log size is at
most `d log m`. -/
@[expose] def trivialMatching : Prop :=
  ∀ m d N : ℕ, 2 ≤ m → 1 ≤ N → ∀ u v : Fin N → Fin d → ZMod m,
    (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
    Function.Injective u ∧ bits N ≤ d * bits m

/-- Claim `matching-crossover`. For a modulus `m ≥ 2` and any exponent `C`, the upper bound
`m^C √d` on the log size is strictly below the trivial bound `d log m` whenever
`d > m^(2C) / (log m)²`. -/
@[expose] def matchingCrossover : Prop :=
  ∀ (m d : ℕ) (C : ℝ), 2 ≤ m → (m : ℝ) ^ (2 * C) / bits m ^ 2 < d →
    (m : ℝ) ^ C * Real.sqrt d < d * bits m

/-- Claim `fixed`, for matching vector families `(u i, v i)`, `i < N`, modulo `m` in
dimension `d`.

* The empty list (`N = 0`) is a matching family and satisfies the size bound
  `N ≤ 2^(m^C √d)`, for every modulus, dimension and exponent `C`, with no outside input.
* For each fixed `m ≥ 2` the log size of a nonempty family is `O_m(√d)`, in
  every dimension.
* For `m = d^o(1)`, with arbitrary prime factors, the log size of a nonempty
  family is at most `d^(1/2 + o(1))`: for every `ε > 0` some `δ > 0` gives the bound
  `d^(1/2 + ε)` for all moduli `2 ≤ m ≤ d^δ` and dimensions `d ≥ 1`. -/
@[expose] def fixed : Prop :=
  (∀ (m d : ℕ) (C : ℝ) (u v : Fin 0 → Fin d → ZMod m),
      (∀ i j, dot (u i) (v j) = 0 ↔ i = j) ∧
        ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ C * Real.sqrt d)) ∧
    ((∀ m : ℕ, 2 ≤ m → ∃ A : ℝ, 0 < A ∧ ∀ d N : ℕ, 1 ≤ N →
        ∀ u v : Fin N → Fin d → ZMod m, (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
        bits N ≤ A * Real.sqrt d) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m d N : ℕ, 2 ≤ m → 1 ≤ d →
        (m : ℝ) ≤ (d : ℝ) ^ δ → 1 ≤ N → ∀ u v : Fin N → Fin d → ZMod m,
        (∀ i j, dot (u i) (v j) = 0 ↔ i = j) → bits N ≤ (d : ℝ) ^ (1 / 2 + ε)))

end ApproximateDuality.Families

/-! # Statements: mixing, repetition, products and one bit

Proof-free statements of the claims `thm-mix-lower`, `thm-rate-order`, `thm-rate-upper`,
`accuracy`, `one-bit` and `products`: Theorems 1.4 and 1.5 of the main text, the two remarks
after Theorem 1.5, and the product step of Section 8. All logarithms are in bits.

For a list `p` of laws, `sumMass p` is the law of the sum of independent draws and
`repeatedMass p t` is the law `P^{*t}` of the sum of `t` independent repetitions of the list.
Collision entropy is `H₂ = -log ∑_z P(z)²` and min-entropy is `H_∞ = -log max_z P(z)`, written
with `⨆` over the finitely many points. `collision r B` is `H₂(q_B X)` for `X` of law `r`. For
real `s`, the minimum `M_s = min_B {log |B| + s ∑ᵢ H₂(q_B Xᵢ)}` over the finitely many
subgroups `B` is written with `⨅`. -/

namespace ApproximateDuality.Growth

/-- Theorem 1.4, lower estimate (`thm-mix-lower`). For independent summands `X₁, …, X_t` on a
finite abelian group `G` and every subgroup `B ≤ G`, the collision entropy `d = H₂(∑ⱼ Xⱼ)` is at
most `log |B| + ∑ⱼ H₂(q_B Xⱼ)`. -/
@[expose] def mixLower : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (t : ℕ) (p : Fin t → Law G) (B : AddSubgroup G),
    -bits (∑ z, (sumMass p z) ^ 2) ≤ logSize B + ∑ j, collision (p j) B

/-- Theorem 1.5, middle inequality (`thm-rate-order`). For independent laws `X₁, …, X_k` on a
finite abelian group, the sum `P^{*t}` of `t` repetitions of the list satisfies
`H_∞(P^{*t}) ≤ H₂(P^{*t})`. -/
@[expose] def rateOrder : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k : ℕ) (p : Fin k → Law G) (t : ℕ),
    -bits (⨆ z, repeatedMass p t z) ≤ -bits (∑ z, (repeatedMass p t z) ^ 2)

/-- Theorem 1.5, upper inequality (`thm-rate-upper`). For independent laws `X₁, …, X_k` on a
finite abelian group, the sum `P^{*t}` of `t` repetitions of the list satisfies
`H₂(P^{*t}) ≤ M_t = min_B {log |B| + t ∑ᵢ H₂(q_B Xᵢ)}`. -/
@[expose] def rateUpper : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k : ℕ) (p : Fin k → Law G) (t : ℕ),
    -bits (∑ z, (repeatedMass p t z) ^ 2) ≤
      ⨅ B : AddSubgroup G, (logSize B + (t : ℝ) * ∑ i, collision (p i) B)

/-- Main text after Theorem 1.5 (`accuracy`). There is an
absolute `C ≥ 1` such that for `qG = 0`, `q ≥ 2`, `k ≥ 1` independent laws, real `s ≥ 1` and
`0 < ε < 1`, every `t ≥ q^C s log(2/ε)` repetitions of the list reach min-entropy
`H_∞(P^{*t}) ≥ (1 - ε) M_s`. -/
@[expose] def accuracy : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q k t : ℕ, 2 ≤ q → 1 ≤ k →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Fin k → Law F) (s ε : ℝ), 1 ≤ s → 0 < ε → ε < 1 →
    (q : ℝ) ^ C * s * bits (2 / ε) ≤ t →
    (1 - ε) * (⨅ B : AddSubgroup F, (logSize B + s * ∑ i, collision (p i) B)) ≤
      -bits (⨆ z, repeatedMass p t z)

/-- Main text after Theorem 1.5 (`one-bit`). Take `k = 1` and `X₁` Bernoulli of parameter
`1/(2s)` on one bit, so `P(X₁ = 1) = 1/(2s)`, with real `s ≥ 2`. Then `M_s = 1`, since
`(1 - 1/s + 1/(2s²))^s ≤ e^{-3/4} < 1/2`, and `1/s ≤ -log(1 - 1/s) ≤ 2/s`. After `t` draws the
bias `P^{*t}(0) - P^{*t}(1)` of the sum is `(1 - 1/s)^t` and the min-entropy deficit
`M_s - H_∞(P^{*t})` is `log(1 + (1 - 1/s)^t)`. Reaching min-entropy `(1 - ε) M_s` with `ε > 0`
requires `t ≥ s log(1/ε) / 2`, so `t = Ω(s log(1/ε))`. -/
@[expose] def oneBit : Prop :=
  ∀ s : ℝ, 2 ≤ s → ∀ p : Fin 1 → Law (ZMod 2), (p 0).mass 1 = 1 / (2 * s) →
    (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) = 1 ∧
    (1 - 1 / s + 1 / (2 * s ^ 2)) ^ s ≤ Real.exp (-3 / 4) ∧ Real.exp (-3 / 4) < 1 / 2 ∧
    1 / s ≤ -bits (1 - 1 / s) ∧ -bits (1 - 1 / s) ≤ 2 / s ∧
    ∀ t : ℕ, repeatedMass p t 0 - repeatedMass p t 1 = (1 - 1 / s) ^ t ∧
      (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) -
          -bits (⨆ z, repeatedMass p t z) = bits (1 + (1 - 1 / s) ^ t) ∧
      ∀ ε : ℝ, 0 < ε →
        (1 - ε) * (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) ≤
          -bits (⨆ z, repeatedMass p t z) →
        s * bits (1 / ε) / 2 ≤ t

/-- Section 8, products (`products`). Replace each input law `Xᵢ` on `G` with the law on `G^N`
of `N` independent copies, whose mass at `x` is `∏ⱼ P(Xᵢ = xⱼ)`. Then for real `s ≥ 1` the
minimum `M_s` of the list of product laws is exactly `N M_s`. -/
@[expose] def products : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k : ℕ) (p : Fin k → Law G) (s : ℝ), 1 ≤ s →
    ∀ (N : ℕ) (P : Fin k → Law (Fin N → G)), (∀ i x, (P i).mass x = ∏ j, (p i).mass (x j)) →
    (⨅ B : AddSubgroup (Fin N → G), (logSize B + s * ∑ i, collision (P i) B)) =
      (N : ℝ) * ⨅ B : AddSubgroup G, (logSize B + s * ∑ i, collision (p i) B)

end ApproximateDuality.Growth

/-! # Statements: weights, modulus, crossover and the noise estimates of Section 4

Proof-free statements, one per claim of `claims.json`: `weights`, `modulus` and `crossover`
(the remarks after `thm:dual` in `main.tex`) and `independent-addition`, `dilate`, `blocks`
and `digits` (`noise.tex`).

Conventions. All logarithms are in bits. For a law `P` on a finite sample space and a random
variable `X` the Shannon entropy `H(X)` is the entropy of the level sets of `X`,
`recordEntropy P (fun ω ω' => X ω = X ω')`; a joint entropy `H(X, S)` uses the relation
`X ω = X ω' ∧ S ω = S ω'`, and conditional entropy is `H(X | S) = H(X, S) - H(S)`. The
probability `P(X = a)` is `∑ ω, if X ω = a then P.mass ω else 0`; independence and conditional
independence are stated as equations between such masses. For a law `ν` of `Y` and an
independent copy `Y'`, `H(Y) = quotientEntropy ν ⊥` and `H(Y - Y') = differenceEntropy ν`, so
`Δ(Y) = differenceEntropy ν - quotientEntropy ν ⊥`. For a list `p` the collision entropy of `j`
repetitions is `d_j = -bits (∑ z, repeatedMass p j z ^ 2)`. -/

namespace ApproximateDuality.Noise

/-- **Weights** (`main.tex`, "The restriction on weights"). Let `X` be a fair bit and `Y = 1`,
the fixed nontrivial character of `ZMod 2` under the pairing `χ(x, y) = (-1)^(xy)`, and take
the weights `f(x) = (-1)^x` and `g = 1`. Then `χ` is perfect, the weights have modulus at most
one and the weighted bias is one (so `h = 0`), yet constancy of the pairing costs a bit on the
first side: every constant rectangle whose second coset has positive mass loses at least one
bit on the first side, and a loss of one bit is attained. -/
@[expose] def weights : Prop :=
  ∀ p r : Law (ZMod 2), (∀ x, p.mass x = 1 / 2) → (∀ y, r.mass y = if y = 1 then 1 else 0) →
    let χ : ZMod 2 → ZMod 2 → ℂ := fun x y => if x * y = 0 then 1 else -1
    let f : ZMod 2 → ℂ := fun x => if x = 0 then 1 else -1
    let g : ZMod 2 → ℂ := fun _ => 1
    perfect χ ∧ (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * χ x y‖ = 1 ∧
      rectangle p r χ 1 ∧
      ∀ (L : ℝ) (H K : AddSubgroup (ZMod 2)) (x₀ y₀ : ZMod 2),
        (2 : ℝ) ^ (-L) ≤ cosetMass p H x₀ → 0 < cosetMass r K y₀ →
        (∀ z w, z - x₀ ∈ H → w - y₀ ∈ K → χ z w = χ x₀ y₀) → 1 ≤ L

/-- **Modulus** (`main.tex`, "For the dot product on `(ℤ/mℤ)^d`"). Take `q = m`, which kills
`(ℤ/m)^d`, and `χ(x, y) = exp (2πi x·y / m)`. Then `n = log |(ℤ/m)^d| = d log m`, and with an
absolute exponent `C ≥ 1` (`thm:dual`) the weighted conclusion holds for the
dot product: a constant phase fixes the residue, so the two cosets carry a constant value of
`x·y`, each with mass at least `2^{-m^C √(n h)}`. -/
@[expose] def modulus : Prop :=
  (∀ (m d : ℕ) [NeZero m],
    (∀ x : Fin d → ZMod m, m • x = 0) ∧ bits (Fintype.card (Fin d → ZMod m)) = d * bits m) ∧
  (∃ C : ℝ, 1 ≤ C ∧ ∀ (m d : ℕ) [NeZero m], 2 ≤ m →
    let χ : (Fin d → ZMod m) → (Fin d → ZMod m) → ℂ := fun x y =>
      Complex.exp (2 * Real.pi * Complex.I * ((dot x y).val : ℂ) / m)
    let n : ℝ := d * bits m
    ∀ (p r : Law (Fin d → ZMod m)) (f g : (Fin d → ZMod m) → ℂ) (h : ℝ),
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h → h ≤ n →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * χ x y‖ →
      rectangle p r dot ((m : ℝ) ^ C * Real.sqrt (n * h)))

/-- **Crossover** (`main.tex`, "The estimate improves on the point bound"). The point bound
(claim `points`, not restated here) retains a most likely point at a loss of at most
`n = log |F|` bits, and `n` is the worst case: under the uniform law every point has mass
exactly `2^{-n}`. With the exponent `C ≥ 1` of `thm:dual`, whenever
`q^{2C} h < n` the duality estimate gives a constant rectangle at loss `q^C √(n h)`, and this
loss is below `n`. The bound `h ≤ n` of `thm:dual` is not assumed. -/
@[expose] def crossover : Prop :=
  (∀ (F : Type) [Fintype F] [AddCommGroup F] (p : Law F),
    (∀ x, p.mass x = 1 / (Fintype.card F : ℝ)) →
      ∀ x, cosetMass p ⊥ x = (2 : ℝ) ^ (-bits (Fintype.card F))) ∧
  (∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      (q : ℝ) ^ (2 * C) * h < n →
      (q : ℝ) ^ C * Real.sqrt (n * h) < n ∧
        rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h)))

/-- **Independent addition** (`noise.tex`). For independent `A, B, C` the gain
`H(A + B + C) - H(A + B)` is at most `H(A + C) - H(A)`. The estimate applies to conditionally
independent laws at each value of a conditioning variable `S`, hence holds for the conditional
entropies `H(· | S) = H(·, S) - H(S)` when `A, B, C` are conditionally independent given `S`:
`P(A = a, B = b, C = c, S = s) P(S = s)² = P(A = a, S = s) P(B = b, S = s) P(C = c, S = s)`. -/
@[expose] def independentAddition : Prop :=
  (∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (P : Law Ω) (A B C : Ω → G),
    (∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      (∑ ω, if A ω = a then P.mass ω else 0) * (∑ ω, if B ω = b then P.mass ω else 0) *
        (∑ ω, if C ω = c then P.mass ω else 0)) →
    let H := fun X : Ω → G => recordEntropy P (fun ω ω' => X ω = X ω')
    H (fun ω => A ω + B ω + C ω) - H (fun ω => A ω + B ω) ≤
      H (fun ω => A ω + C ω) - H A) ∧
  (∀ (Ω G σ : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] [Fintype σ] (P : Law Ω)
    (A B C : Ω → G) (S : Ω → σ),
    (∀ a b c s, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if S ω = s then P.mass ω else 0) ^ 2 =
      (∑ ω, if A ω = a ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if B ω = b ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if C ω = c ∧ S ω = s then P.mass ω else 0)) →
    let HS := fun X : Ω → G => recordEntropy P (fun ω ω' => X ω = X ω' ∧ S ω = S ω') -
      recordEntropy P (fun ω ω' => S ω = S ω')
    HS (fun ω => A ω + B ω + C ω) - HS (fun ω => A ω + B ω) ≤
      HS (fun ω => A ω + C ω) - HS A)

/-- **Dilate** (`noise.tex`). For independent copies `A, B, C` of `Y` with law `ν`,
`H(A - [2]B) + H(C) ≤ H(A - B - C) + H(C - B) ≤ 2 H(Y) + 3 Δ(Y)`, and for independent copies
`A, B` of `Y` the entropy of `A - [2]B` is at most `H(Y) + 3 Δ(Y)`, where
`Δ(Y) = H(Y - Y') - H(Y)`. -/
@[expose] def dilate : Prop :=
  (∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (P : Law Ω) (ν : Law G)
    (A B C : Ω → G),
    (∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      ν.mass a * ν.mass b * ν.mass c) →
    let H := fun X : Ω → G => recordEntropy P (fun ω ω' => X ω = X ω')
    let Δ := differenceEntropy ν - quotientEntropy ν ⊥
    H (fun ω => A ω - 2 • B ω) + H C ≤ H (fun ω => A ω - B ω - C ω) + H (fun ω => C ω - B ω) ∧
      H (fun ω => A ω - B ω - C ω) + H (fun ω => C ω - B ω) ≤
        2 * quotientEntropy ν ⊥ + 3 * Δ) ∧
  (∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (P : Law Ω) (ν : Law G)
    (A B : Ω → G),
    (∀ a b, (∑ ω, if A ω = a ∧ B ω = b then P.mass ω else 0) = ν.mass a * ν.mass b) →
    recordEntropy P (fun ω ω' => A ω - 2 • B ω = A ω' - 2 • B ω') ≤
      quotientEntropy ν ⊥ + 3 * (differenceEntropy ν - quotientEntropy ν ⊥))

/-- **Blocks** (`noise.tex`, proof of `lem:nine`, "Given `S`, the return tests"). Take `4a`
repetitions of a list `p` of `k` laws on `G`, in blocks of `2a`, `a` and `a` copies of the
list; entry `i` of each block is entry `i mod k` of `p` (law `L i`). Replace each entry with the
difference of two independent copies (law `D i`) and condition the sum of all differences to
vanish (law `P`). The event has probability `E = 2^{-d}`, `d = d_{4a}`; put `e = d - d_a`. Let
`Z` be the first `2a` lists of differences as one tuple, `S` its sum, and `Y₁, Y₂` the sums of
the next and the last `a` lists. Then `Y₁ + Y₂ = -S` almost surely, `Z` and `(Y₁, Y₂)` are
conditionally independent given `S`, every atom of `(Y₁, Y₂)` is at most `2^{d - 3 d_a}`,
`H(Y₁, Y₂) ≥ 2d - 3e`, `H(Y₁ | S) ≥ d - 3e`, `H(Y₁), H(Y₂) ≥ d - 3e`, `I(Y₁; Y₂) ≤ 3e`, and for
conditional laws `ν s` of `Y₁` given `S = s`,
`Δ(Y₁ | S) ≤ 6 I(Y₁; Y₂) + 4 H(S) - 2 H(Y₁) - 2 H(Y₂) ≤ 18 e`. -/
@[expose] def blocks : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k a : ℕ) (p : Fin k → Law G),
    let L : Fin (2 * a * k + (a * k + a * k)) → Law G :=
      Fin.append (fun i : Fin (2 * a * k) => p i.modNat)
        (Fin.append (fun i : Fin (a * k) => p i.modNat) (fun i : Fin (a * k) => p i.modNat))
    let D := fun (i : Fin (2 * a * k + (a * k + a * k))) (z : G) =>
      ∑ x, (L i).mass x * (L i).mass (x - z)
    let E := ∑ w : Fin (2 * a * k + (a * k + a * k)) → G,
      if ∑ i, w i = 0 then ∏ i, D i (w i) else 0
    let d := -bits (∑ z, repeatedMass p (4 * a) z ^ 2)
    let da := -bits (∑ z, repeatedMass p a z ^ 2)
    let e := d - da
    ∀ P : Law (Fin (2 * a * k + (a * k + a * k)) → G),
      (∀ w, P.mass w = (if ∑ i, w i = 0 then ∏ i, D i (w i) else 0) / E) →
    let Z := fun (w : Fin (2 * a * k + (a * k + a * k)) → G) (i : Fin (2 * a * k)) =>
      w (Fin.castAdd (a * k + a * k) i)
    let Y₁ := fun w : Fin (2 * a * k + (a * k + a * k)) → G =>
      ∑ i : Fin (a * k), w (Fin.natAdd (2 * a * k) (Fin.castAdd (a * k) i))
    let Y₂ := fun w : Fin (2 * a * k + (a * k + a * k)) → G =>
      ∑ i : Fin (a * k), w (Fin.natAdd (2 * a * k) (Fin.natAdd (a * k) i))
    let S := fun w : Fin (2 * a * k + (a * k + a * k)) → G => ∑ i, Z w i
    let H := fun X : (Fin (2 * a * k + (a * k + a * k)) → G) → G =>
      recordEntropy P (fun w w' => X w = X w')
    let H₁₂ := recordEntropy P (fun w w' => Y₁ w = Y₁ w' ∧ Y₂ w = Y₂ w')
    let H₁S := recordEntropy P (fun w w' => Y₁ w = Y₁ w' ∧ S w = S w')
    let I := H Y₁ + H Y₂ - H₁₂
    E = (2 : ℝ) ^ (-d) ∧
    (∀ w, 0 < P.mass w → Y₁ w + Y₂ w = -S w) ∧
    (∀ z y₁ y₂ s,
      (∑ w, if Z w = z ∧ Y₁ w = y₁ ∧ Y₂ w = y₂ ∧ S w = s then P.mass w else 0) *
          (∑ w, if S w = s then P.mass w else 0) =
        (∑ w, if Z w = z ∧ S w = s then P.mass w else 0) *
          (∑ w, if Y₁ w = y₁ ∧ Y₂ w = y₂ ∧ S w = s then P.mass w else 0)) ∧
    (∀ y₁ y₂, (∑ w, if Y₁ w = y₁ ∧ Y₂ w = y₂ then P.mass w else 0) ≤ (2 : ℝ) ^ (d - 3 * da)) ∧
    2 * d - 3 * e ≤ H₁₂ ∧ d - 3 * e ≤ H₁S - H S ∧ d - 3 * e ≤ H Y₁ ∧ d - 3 * e ≤ H Y₂ ∧
    I ≤ 3 * e ∧
    ∀ ν : G → Law G,
      (∀ s y, (ν s).mass y * (∑ w, if S w = s then P.mass w else 0) =
        ∑ w, if Y₁ w = y ∧ S w = s then P.mass w else 0) →
      ∑ s, (∑ w, if S w = s then P.mass w else 0) *
          (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) ≤
        6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ∧
      6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ≤ 18 * e

/-- **Digits** (`noise.tex`, proof of `lem:nine`, "For fixed coefficients `z`"). On the
return of `blocks` (same `L`, `D`, `E`, `P`, `Z`, `Y₁`, `S`, `d = d_{4a}`, `e = d_{4a} - d_a`),
each fixed linear form `T = ∑ᵢ cᵢ Zᵢ` on the first two blocks, with coefficients `cᵢ` in
`{0, …, q - 1}`, satisfies `H(T | S) ≤ H(T + Y' | S) ≤ d + 57 ⌈log q⌉ e`. Here `Y'` is a copy of
`Y₁` given `S`, independent of `Z` given `S`; since `Z` and `Y₁` are themselves conditionally
independent given `S`, the conditional law of `(Z, Y')` is that of `(Z, Y₁)`, so
`H(T + Y' | S) = H(T + Y₁ | S)`. -/
@[expose] def digits : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k a : ℕ) (p : Fin k → Law G),
    let L : Fin (2 * a * k + (a * k + a * k)) → Law G :=
      Fin.append (fun i : Fin (2 * a * k) => p i.modNat)
        (Fin.append (fun i : Fin (a * k) => p i.modNat) (fun i : Fin (a * k) => p i.modNat))
    let D := fun (i : Fin (2 * a * k + (a * k + a * k))) (z : G) =>
      ∑ x, (L i).mass x * (L i).mass (x - z)
    let E := ∑ w : Fin (2 * a * k + (a * k + a * k)) → G,
      if ∑ i, w i = 0 then ∏ i, D i (w i) else 0
    let d := -bits (∑ z, repeatedMass p (4 * a) z ^ 2)
    let e := d - -bits (∑ z, repeatedMass p a z ^ 2)
    ∀ P : Law (Fin (2 * a * k + (a * k + a * k)) → G),
      (∀ w, P.mass w = (if ∑ i, w i = 0 then ∏ i, D i (w i) else 0) / E) →
    let Z := fun (w : Fin (2 * a * k + (a * k + a * k)) → G) (i : Fin (2 * a * k)) =>
      w (Fin.castAdd (a * k + a * k) i)
    let Y₁ := fun w : Fin (2 * a * k + (a * k + a * k)) → G =>
      ∑ i : Fin (a * k), w (Fin.natAdd (2 * a * k) (Fin.castAdd (a * k) i))
    let S := fun w : Fin (2 * a * k + (a * k + a * k)) → G => ∑ i, Z w i
    let HS := fun X : (Fin (2 * a * k + (a * k + a * k)) → G) → G =>
      recordEntropy P (fun w w' => X w = X w' ∧ S w = S w') -
        recordEntropy P (fun w w' => S w = S w')
    ∀ (q : ℕ) (c : Fin (2 * a * k) → Fin q),
      let T := fun w : Fin (2 * a * k + (a * k + a * k)) → G => ∑ i, (c i).val • Z w i
      HS T ≤ HS (fun w => T w + Y₁ w) ∧
        HS (fun w => T w + Y₁ w) ≤ d + 57 * Nat.clog 2 q * e

/-- The two remaining sums need not be independent under the return law.
A single bit per list and four lists suffice. -/
@[expose] def dependent : Prop :=
  ∃ p : Law (ZMod 2), p.mass 1 = 1 / 4 ∧
    let μ : ZMod 2 → ℝ := fun z => ∑ x, p.mass x * p.mass (x - z)
    let J : ZMod 2 → ZMod 2 → ℝ := fun a b => ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
      if d₁ + d₂ + d₃ + d₄ = 0 ∧ d₃ = a ∧ d₄ = b then μ d₁ * μ d₂ * μ d₃ * μ d₄ else 0
    let R : ℝ := ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
      if d₁ + d₂ + d₃ + d₄ = 0 then μ d₁ * μ d₂ * μ d₃ * μ d₄ else 0
    (μ 0 = 5 / 8 ∧ μ 1 = 3 / 8) ∧ (R = 1028 / 2048 ∧ 0 < R) ∧
    (J 0 0 = 425 / 2048 ∧ J 0 1 = 225 / 2048 ∧ J 1 0 = 225 / 2048 ∧ J 1 1 = 153 / 2048) ∧
    (∑ a, ∑ b, J a b / R = 1) ∧
    J 0 0 / R * (J 1 1 / R) - J 0 1 / R * (J 1 0 / R) = (30 / 257) ^ 2 ∧
    ¬ ∀ a b, J a b / R = (∑ b', J a b' / R) * ∑ a', J a' b / R

end ApproximateDuality.Noise

/-! # Statements of the pairing claims of Sections 3.1 and 5

Proof-free statements of the claims `slope-image`, `slope-entropy`, `binary-shortcut`,
`jensen`, `moments`, `lengthad`, `descent`, `near-unit` and `weighted-small`, written in the
reviewed vocabulary of `ApproximateDuality`.

Conventions, all written out where they are used:
* `n = log |G|` is `bits (Fintype.card G)`.
* A law `p` on `G` has slope at least `α`, `0 < α ≤ 1`, when every coset of index `r` has mass
  at most `r^(-α)`, that is `cosetMass p A x ≤ A.index ^ (-α)` for all `A` and `x`.
* `tX` is the sum of `t` independent copies of `X`, with law `sumMass (fun _ : Fin t => p)`,
  and `H₂(tX) = -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)` is its collision entropy.
* For even `t` the law of `A = (t/2)(X - X')` at `z` is `∑ x, P(x) P(x - z)`, where `P` is the
  law of `(t/2)X`, since `A = U - U'` for independent copies `U, U'` of `(t/2)X`.
* The weighted bias of independent `X, Y` is `‖∑ x, ∑ y, p(x) r(y) f(x) g(y) e(x, y)‖`. -/

namespace ApproximateDuality.Pairing

/-- Claim `slope-image` (Section 3.1, "A slope bound passes to quotients"). Let `φ : G → G'` be
a surjective homomorphism of finite abelian groups and `P` the image law of `p`. The inverse
image of a coset of `B ≤ G'` is a coset of `φ⁻¹(B)`, with the same mass and the same index.
Hence a slope at least `α`, `0 < α ≤ 1`, passes from `p` to `P`. -/
@[expose] def slopeImage : Prop :=
  ∀ (G G' : Type) [Fintype G] [Fintype G'] [AddCommGroup G] [AddCommGroup G'] (φ : G →+ G'),
    Function.Surjective φ → ∀ (p : Law G) (P : Law G'),
    (∀ y, P.mass y = ∑ x, if φ x = y then p.mass x else 0) →
    (∀ (B : AddSubgroup G') (x : G),
      cosetMass P B (φ x) = cosetMass p (B.comap φ) x ∧ (B.comap φ).index = B.index) ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α)) →
      ∀ (B : AddSubgroup G') (y : G'), cosetMass P B y ≤ (B.index : ℝ) ^ (-α)

/-- Claim `slope-entropy` (Section 3.1). If `p` has slope at least `α`, `0 < α ≤ 1`, then
`H₂(q_B X) ≥ α (n - log |B|)` for every subgroup `B`, where `H₂(q_B X)` is the collision entropy
of the projection to `G/B`. As `n - log |B|` is the log size of `G/B`, this says that `p` is
spread with parameter `α` in the sense of Section 8. -/
@[expose] def slopeEntropy : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (p : Law G) (α : ℝ), 0 < α → α ≤ 1 →
    (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α)) →
    ∀ B : AddSubgroup G, α * (bits (Fintype.card G) - logSize B) ≤ collision p B

/-- Claim `binary-shortcut` (Section 3.1). There is `C' ≥ 1` such that for a
finite abelian group `G` with `2x = 0` for all `x`, of log order `n`, and a law `X` of slope at
least `α`, `0 < α ≤ 1`, after `t ≥ 6 C' / α` copies `d ≥ 3n/4`. Here `d = H₂(tX)`, so that
`2^(-d)` is the probability that the sum of the `t` independent differences `X_j - X_j'`
vanishes. -/
@[expose] def binaryShortcut : Prop :=
  ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (G : Type) [Fintype G] [AddCommGroup G],
    (∀ x : G, 2 • x = 0) → ∀ (p : Law G) (α : ℝ), 0 < α → α ≤ 1 →
    (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α)) →
    ∀ t : ℕ, 6 * C' / α ≤ t →
      3 * bits (Fintype.card G) / 4 ≤ -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)

/-- Claim `moments` (opening of Section 5). Let `e` be a perfect pairing of finite abelian groups
`G` and `D`, with `n = log |G|`, let `X, Y` be independent with laws `p, r`, let the weights
have modulus at most one and let `a, b` be positive and even. With `A = (a/2)(X - X')` and
`B = (b/2)(Y - Y')`, the expectation `E χ(A, B)` is real and nonnegative and
`β^(ab) ≤ E χ(A, B) ≤ 2^((n - H₂(a X) - H₂(b Y))/2)`, where `β` is the weighted bias. -/
@[expose] def moments : Prop :=
  ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D] (e : G → D → ℂ),
    perfect e → ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → ∀ a b : ℕ, 0 < a → Even a → 0 < b → Even b →
    let n := bits (Fintype.card G)
    let β := ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖
    let H₂X := -bits (∑ z, sumMass (fun _ : Fin a => p) z ^ 2)
    let H₂Y := -bits (∑ w, sumMass (fun _ : Fin b => r) w ^ 2)
    let lawA : G → ℝ := fun z =>
      ∑ x, sumMass (fun _ : Fin (a / 2) => p) x * sumMass (fun _ : Fin (a / 2) => p) (x - z)
    let lawB : D → ℝ := fun w =>
      ∑ y, sumMass (fun _ : Fin (b / 2) => r) y * sumMass (fun _ : Fin (b / 2) => r) (y - w)
    let EχAB : ℂ := ∑ z, ∑ w, (lawA z : ℂ) * lawB w * e z w
    EχAB = ((‖EχAB‖ : ℝ) : ℂ) ∧ β ^ (a * b) ≤ ‖EχAB‖ ∧
      ‖EχAB‖ ≤ (2 : ℝ) ^ ((n - H₂X - H₂Y) / 2)

/-- Claim `jensen`, the bound (5.1). There is an absolute constant `C₀ ≥ 1`, the
exponent of the entropy estimate of Section 4, with the following property. Let `q ≥ 2` kill
`G`, let `e` be a perfect pairing of `G` with `D`, `n = log |G|`, let the weights have modulus
at most one and let the laws have slopes at least `α₁, α₂ ∈ (0, 1]`.
For even `tᵢ ≥ q^C₀ / αᵢ`, with `A = (t₁/2)(X - X')` and `B = (t₂/2)(Y - Y')`, the expectation
`E χ(A, B)` is real and nonnegative and `β^(t₁t₂) ≤ E χ(A, B) ≤ 2^(-n/4)`. -/
@[expose] def jensen : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ), (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
    ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ 1 → 0 < α₂ → α₂ ≤ 1 →
    (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α₁)) →
    (∀ (B : AddSubgroup D) (y : D), cosetMass r B y ≤ (B.index : ℝ) ^ (-α₂)) →
    ∀ t₁ t₂ : ℕ, Even t₁ → Even t₂ → (q : ℝ) ^ C₀ / α₁ ≤ t₁ → (q : ℝ) ^ C₀ / α₂ ≤ t₂ →
    let β := ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖
    let lawA : G → ℝ := fun z =>
      ∑ x, sumMass (fun _ : Fin (t₁ / 2) => p) x * sumMass (fun _ : Fin (t₁ / 2) => p) (x - z)
    let lawB : D → ℝ := fun w =>
      ∑ y, sumMass (fun _ : Fin (t₂ / 2) => r) y * sumMass (fun _ : Fin (t₂ / 2) => r) (y - w)
    let χAB : ℂ := ∑ z, ∑ w, (lawA z : ℂ) * lawB w * e z w
    χAB = ((‖χAB‖ : ℝ) : ℂ) ∧ β ^ (t₁ * t₂) ≤ ‖χAB‖ ∧
      ‖χAB‖ ≤ (2 : ℝ) ^ (-bits (Fintype.card G) / 4)

/-- Claim `lengthad`, the display `lengthad` of Section 5.1. Let `q ≥ 2`, `C₀ ≥ 0`,
`1 ≤ h ≤ n` and `α = q^C₂ √(h/n) < 1` with `C₂ = C₀ + 4`. The least admissible even `t`, that
is the least even `t ≥ q^C₀ / α`, is at most `3 q^C₀ / α` and at most `√(n/h)/4`, and
`4(h + 1) t² ≤ n/2`. -/
@[expose] def lengthad : Prop :=
  ∀ (q : ℕ) (C₀ h n : ℝ), 2 ≤ q → 0 ≤ C₀ → 1 ≤ h → h ≤ n →
    let α := (q : ℝ) ^ (C₀ + 4) * Real.sqrt (h / n)
    α < 1 → ∀ t : ℕ, Even t → (q : ℝ) ^ C₀ / α ≤ t →
    (∀ t' : ℕ, Even t' → (q : ℝ) ^ C₀ / α ≤ t' → t ≤ t') →
    (t : ℝ) ≤ 3 * (q : ℝ) ^ C₀ / α ∧ (t : ℝ) ≤ Real.sqrt (n / h) / 4 ∧
      4 * (h + 1) * (t : ℝ) ^ 2 ≤ n / 2

/-- Claim `descent` (Section 5.1, the duality estimate for `h ≥ 1`). There are
absolute constants `C₀ ≥ 0`, the exponent of the entropy estimate of Section 4, and `C₃ ≥ 1`
such that the following hold when `q ≥ 2`
kills `G`, `e` is a perfect pairing of `G` with `D`, `n = log |G|`, the weights have modulus at
most one and the weighted bias is at least `2^(-h)` with `h ≥ 1`.

* Selection and halving. Unless the point bound suffices, that is when `h ≤ n` and
  `α = q^(C₀+4) √(h/n) < 1`, there are cosets `x₀ + U` and `y₀ + V` carrying pieces of mass at
  least `2^(-h-3-αn)` whose conditional laws `u, v`, translated to `U, V`, have slope at least
  `α` and conditional absolute weighted bias at least `2^(-h-1)`. The pairing on `U × V`
  descends to a perfect pairing `E` of `U/(U ∩ V^⊥)` with `V/(V ∩ U^⊥)`. With the projected
  laws `P, R` and new weights of modulus at most one the weighted expectation is unchanged,
  `P, R` have slope at least `α`, and the log size is at most `n/2`.
* Cost. There is a constant rectangle with loss at most `q^C₃ √(n h)` on each side, which
  includes the lifts. -/
@[expose] def descent : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 1 ≤ h →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
    let n := bits (Fintype.card G)
    let α := (q : ℝ) ^ (C₀ + 4) * Real.sqrt (h / n)
    (h ≤ n → α < 1 →
      ∃ (U : AddSubgroup G) (V : AddSubgroup D) (x₀ : G) (y₀ : D) (u : Law U) (v : Law V),
        (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ cosetMass p U x₀ ∧
        (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ cosetMass r V y₀ ∧
        (∀ z : U, (2 : ℝ) ^ (-(h + 3 + α * n)) * u.mass z ≤ p.mass (x₀ + z)) ∧
        (∀ w : V, (2 : ℝ) ^ (-(h + 3 + α * n)) * v.mass w ≤ r.mass (y₀ + w)) ∧
        (∀ (A : AddSubgroup U) (z : U), cosetMass u A z ≤ (A.index : ℝ) ^ (-α)) ∧
        (∀ (B : AddSubgroup V) (w : V), cosetMass v B w ≤ (B.index : ℝ) ^ (-α)) ∧
        (2 : ℝ) ^ (-(h + 1)) ≤ ‖∑ z : U, ∑ w : V, (u.mass z : ℂ) * v.mass w *
          f (x₀ + z) * g (y₀ + w) * e (x₀ + z) (y₀ + w)‖ ∧
        ∃ (G' D' : Type) (_ : Fintype G') (_ : Fintype D') (_ : AddCommGroup G')
          (_ : AddCommGroup D') (π : U →+ G') (ρ : V →+ D') (E : G' → D' → ℂ)
          (P : Law G') (R : Law D') (f' : G' → ℂ) (g' : D' → ℂ),
          Function.Surjective π ∧ Function.Surjective ρ ∧
          (∀ z : U, π z = 0 ↔ ∀ w : V, e z w = 1) ∧
          (∀ w : V, ρ w = 0 ↔ ∀ z : U, e z w = 1) ∧
          (∀ (z : U) (w : V), E (π z) (ρ w) = e z w) ∧ perfect E ∧
          (∀ a, P.mass a = ∑ z, if π z = a then u.mass z else 0) ∧
          (∀ b, R.mass b = ∑ w, if ρ w = b then v.mass w else 0) ∧
          (∀ (A : AddSubgroup G') (a : G'), cosetMass P A a ≤ (A.index : ℝ) ^ (-α)) ∧
          (∀ (B : AddSubgroup D') (b : D'), cosetMass R B b ≤ (B.index : ℝ) ^ (-α)) ∧
          (∀ a, ‖f' a‖ ≤ 1) ∧ (∀ b, ‖g' b‖ ≤ 1) ∧
          ∑ a, ∑ b, (P.mass a : ℂ) * R.mass b * f' a * g' b * E a b =
            ∑ z : U, ∑ w : V, (u.mass z : ℂ) * v.mass w *
              f (x₀ + z) * g (y₀ + w) * e (x₀ + z) (y₀ + w) ∧
          bits (Fintype.card G') ≤ n / 2) ∧
    rectangle p r e ((q : ℝ) ^ C₃ * Real.sqrt (n * h))

/-- Claim `near-unit` (Section 5.2, the duality estimate for `0 ≤ h < 1` with `f = g = 1`).
There is an absolute `C ≥ 1` such that, when `q ≥ 2` kills `G`,
`n = log |G|`, `0 ≤ h < 1`, `h ≤ n` and the unweighted bias is at least `2^(-h)`, there is a
constant rectangle with loss `q^C √(n h)` on each side. At `h = 0` the pairing is constant on
the product of the two supports, from equality in the triangle inequality. -/
@[expose] def nearUnit : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e → ∀ (p : Law G) (r : Law D) (h : ℝ),
    let n := bits (Fintype.card G)
    0 ≤ h → h < 1 → h ≤ n →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y‖ →
    (h = 0 → ∀ (x x' : G) (y y' : D), 0 < p.mass x → 0 < p.mass x' → 0 < r.mass y →
      0 < r.mass y' → e x y = e x' y') ∧
    rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h))

/-- Claim `weighted-small` (Section 5.2). There is an absolute `C ≥ 1` such
that, with `L = q^C √(n h)`, the following hold when `q ≥ 2` kills `G`, `n = log |G|`, the
separate complex weights have modulus at most one and the weighted bias is at least `2^(-h)`.
For `h ≥ 1` there is a constant rectangle with loss `L`, so `C` is the constant defining `L` in
the proof, and for `0 < h < 1` there is a constant rectangle with loss `2L + log q` on each
side. -/
@[expose] def weightedSmall : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ),
    let L := (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
    (1 ≤ h → rectangle p r e L) ∧ (0 < h → h < 1 → rectangle p r e (2 * L + bits q))

end ApproximateDuality.Pairing

/-! # Statements: the rank of parity lifts, the sharpness examples and constant cosets

Proof-free statements of four claims of the claim map, one definition per claim.

* `parityRank` (claim `parity-rank`, end of Section `sec:lift`): the least rational rank of an
  integer lift of the binary inner product in dimension `n` is `n`.
* `sharp` (claim `sharp`, Section `sec:sharp`): independent Bernoulli coordinates of parameter
  `√(h/n)/4` have bias `(1 - 2θ²)^n ≥ 2^(-h)`, yet some side of every constant rectangle loses
  `Ω(√(nh))` bits.
* `layer` (claim `layer`, Section `sec:sharp`): for large `n` the words of weight `⌊√n/3⌋` have
  bias at least `7/9`, yet every constant rectangle keeps at most a `2^(1 - ⌊√n/3⌋)` fraction
  of them on one side.
* `cosets` (claim `cosets`, end of the proof of Theorem `thm:dual` for `h ≥ 1`, and Section 1):
  a nonempty constant rectangle of a character pairing extends to a constant product of cosets
  with the same constant, and the direction groups of a constant product of cosets are
  orthogonal.

The binary cube is `Fin n → ZMod 2` with the dot product `dot`. In `sharp` and `layer` a constant
rectangle is an arbitrary product `A × B` of finite sets on which `dot` takes one value `b`.
A Bernoulli law is described through its mass equation and the layer through its membership
equation, so no new helper is needed.
-/

namespace ApproximateDuality.Rank

/-- Claim `parity-rank`. In every dimension `n`, without an agreement assumption, the least
rational rank of an integer lift `M` of the binary inner product on `𝔽₂ⁿ` (that is,
`M x y ≡ x · y mod 2` for all `x, y`) is `n`: some lift has rank exactly `n`, and every lift
has rank at least `n`. -/
@[expose] def parityRank : Prop :=
  ∀ n : ℕ,
    (∃ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
        (∀ x y, (M x y : ZMod 2) = dot x y) ∧ (M.map (fun a => (a : ℚ))).rank = n) ∧
      ∀ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
        (∀ x y, (M x y : ZMod 2) = dot x y) → n ≤ (M.map (fun a => (a : ℚ))).rank

/-- Claim `sharp`. There is an absolute `c > 0` such that for `n ≥ 1` and `0 ≤ h ≤ n`,
independent laws on `𝔽₂ⁿ` whose coordinates are independent and equal to one with probability
`θ = √(h/n)/4` have inner-product bias `(1 - 2θ²)^n` with `(1 - 2θ²)^n ≥ 2^(-h)`, and for all
sets `A, B ⊆ 𝔽₂ⁿ` such that the inner product is constant on `A × B` and both masses
`P(X ∈ A)` and `P(Y ∈ B)` are at least `2^(-L)`, one has `L ≥ c √(nh)`. -/
@[expose] def sharp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (h : ℝ), 1 ≤ n → 0 ≤ h → h ≤ n →
    ∀ p r : Law (Fin n → ZMod 2),
      (∀ x, p.mass x =
        ∏ i, if x i = 0 then 1 - Real.sqrt (h / n) / 4 else Real.sqrt (h / n) / 4) →
      (∀ y, r.mass y =
        ∏ i, if y i = 0 then 1 - Real.sqrt (h / n) / 4 else Real.sqrt (h / n) / 4) →
      ∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1) =
          (1 - 2 * (Real.sqrt (h / n) / 4) ^ 2) ^ n ∧
        (2 : ℝ) ^ (-h) ≤ (1 - 2 * (Real.sqrt (h / n) / 4) ^ 2) ^ n ∧
        ∀ (A B : Finset (Fin n → ZMod 2)) (L : ℝ),
          (∃ b : ZMod 2, ∀ x ∈ A, ∀ y ∈ B, dot x y = b) →
          (2 : ℝ) ^ (-L) ≤ ∑ x ∈ A, p.mass x → (2 : ℝ) ^ (-L) ≤ ∑ y ∈ B, r.mass y →
          c * Real.sqrt (n * h) ≤ L

/-- Claim `layer`. For all sufficiently large `n`, let `S` be the set of words of weight
`r = ⌊√n/3⌋` in `𝔽₂ⁿ`. Uniform independent draws from `S` have inner-product bias at least
`7/9`, and for all sets `A, B ⊆ 𝔽₂ⁿ` such that the inner product is constant on `A × B`, one
side keeps at most a `2^(1 - r)` fraction of `S`: the smaller of `|A ∩ S|` and `|B ∩ S|` is at
most `2^(1 - r) |S|`. -/
@[expose] def layer : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset (Fin n → ZMod 2),
    (∀ x, x ∈ S ↔ (Finset.univ.filter fun i => x i ≠ 0).card = ⌊Real.sqrt n / 3⌋₊) →
    (7 : ℝ) / 9 ≤
        |∑ x ∈ S, ∑ y ∈ S, (if dot x y = 0 then (1 : ℝ) else -1)| / (S.card * S.card) ∧
      ∀ A B : Finset (Fin n → ZMod 2), (∃ b : ZMod 2, ∀ x ∈ A, ∀ y ∈ B, dot x y = b) →
        (min (A ∩ S).card (B ∩ S).card : ℝ) / S.card ≤
          (2 : ℝ) ^ (1 - (⌊Real.sqrt n / 3⌋₊ : ℝ))

/-- Claim `cosets`. Let `e` be a character pairing of finite abelian groups. If `e` is
constant on a nonempty product `S × T`, with value `e x y` for some `x ∈ S`, `y ∈ T`, then `e`
takes the same constant value on a product of cosets `(x + H) × (y + K)` containing `S × T`.
If `e` is constant on a product of cosets `(x + H) × (y + K)`, its direction groups are
orthogonal: `e u v = 1` for all `u ∈ H` and `v ∈ K`. -/
@[expose] def cosets : Prop :=
  ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B] (e : F → B → ℂ),
    perfect e →
    (∀ (S : Set F) (T : Set B) (x : F) (y : B), x ∈ S → y ∈ T →
      (∀ z ∈ S, ∀ w ∈ T, e z w = e x y) →
      ∃ (H : AddSubgroup F) (K : AddSubgroup B),
        (∀ z ∈ S, z - x ∈ H) ∧ (∀ w ∈ T, w - y ∈ K) ∧
        ∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y) ∧
    ∀ (H : AddSubgroup F) (K : AddSubgroup B) (x : F) (y : B),
      (∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y) → ∀ u ∈ H, ∀ v ∈ K, e u v = 1

end ApproximateDuality.Rank

/-! # Statements: conditioning on a return, and integer lifts of the binary inner product

Proof-free statements of the claims `walsh` (Section 7, after Thm. 7.1), `low`,
`record-cost` and `rect` (Section 3). Laws that the development constructs through proofs (the
uniform law on the cube, difference laws and conditioned return laws) enter as universally
quantified laws with explicit mass equations, or through their mass formulas written inline.
All logarithms are in bits.
-/

namespace ApproximateDuality.Return

/-- The claim `walsh` (Section 7, after Thm. 7.1). Let `M` be an integer matrix whose rows and
columns are the points of the binary `n`-cube, with `M x y ≡ x · y (mod 2)`, and let `u` be
the uniform law on the cube. If for independent uniform inputs `M x y = s x + t y` with
probability at least `ρ`, for some integer offsets `s, t`, then the rational rank of `M` is at
least `c n²`, where `c > 0` depends only on `ρ`. Every `n ≥ 0` is allowed. -/
@[expose] def walsh : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (u : Law (Fin n → ZMod 2)), (∀ x, u.mass x = ((2 : ℝ) ^ n)⁻¹) →
    ∀ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
    (∀ x y, (M x y : ZMod 2) = dot x y) →
    (∃ s t : (Fin n → ZMod 2) → ℤ,
      ρ ≤ ∑ x, ∑ y, if M x y = s x + t y then u.mass x * u.mass y else 0) →
    c * (n : ℝ) ^ 2 ≤ ((M.map (fun a => (a : ℚ))).rank : ℝ)

/-- Equation `low` (Section 3). Let `μ_j(z) = ∑_x p_j(x) p_j(x - z)` be the law of the
difference `X_j - X_j'` of independent copies, and condition independent draws `Z_j ∼ μ_j` to
sum to zero: `ν` is the conditioned law and `ρ = (μ_1 * ⋯ * μ_t)(0)` the return probability,
at cost `d = -log ρ`. For a subset `A` of the indices let `P, Q` be the laws before
conditioning of `∑_{j ∈ A} Z_j` and of the complementary sum (`Q` is symmetric, so it is
also the law of minus that sum, as printed), and `R` the law of `∑_{j ∈ A} Z_j` after
conditioning. Both `P` and `Q` are symmetric, `R(x) = 2^d P(x) Q(x)`, and
`H(R) = d - D(R‖P) - D(R‖Q) ≤ d`. Consequently each linear form with coefficients in
`{0, …, q - 1}` has entropy at most `(q - 1)d` under `ν`, and so does their mean `h`. -/
@[expose] def low : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (t : ℕ) (p : Fin t → Law G),
    let μ : Fin t → G → ℝ := fun j z => ∑ x, (p j).mass x * (p j).mass (x - z)
    let ρ : ℝ := ∑ w : Fin t → G, if ∑ j, w j = 0 then ∏ j, μ j (w j) else 0
    let d : ℝ := -bits ρ
    ∀ ν : Law (Fin t → G),
    (∀ z, ν.mass z = (if ∑ j, z j = 0 then ∏ j, μ j (z j) else 0) / ρ) →
    (∀ A : Finset (Fin t),
      let P : G → ℝ := fun x =>
        ∑ w : Fin t → G, if ∑ j ∈ A, w j = x then ∏ j, μ j (w j) else 0
      let Q : G → ℝ := fun x =>
        ∑ w : Fin t → G, if ∑ j ∈ Aᶜ, w j = x then ∏ j, μ j (w j) else 0
      let R : G → ℝ := fun x => ∑ z, if ∑ j ∈ A, z j = x then ν.mass z else 0
      (∀ x, P (-x) = P x) ∧ (∀ x, Q (-x) = Q x) ∧
      (∀ x, R x = (2 : ℝ) ^ d * P x * Q x) ∧
      -∑ x, R x * bits (R x) =
        d - ∑ x, R x * (bits (R x) - bits (P x)) - ∑ x, R x * (bits (R x) - bits (Q x)) ∧
      -∑ x, R x * bits (R x) ≤ d) ∧
    ∀ q : ℕ, 1 ≤ q →
      (∀ c : Fin t → Fin q,
        recordEntropy ν (fun z w => ∑ j, (c j).val • z j = ∑ j, (c j).val • w j) ≤
          ((q : ℝ) - 1) * d) ∧
      (∑ c : Fin t → Fin q,
        recordEntropy ν (fun z w => ∑ j, (c j).val • z j = ∑ j, (c j).val • w j)) /
          ((q : ℝ) ^ t) ≤ ((q : ℝ) - 1) * d

/-- The record cost (Section 3, "A law supported on an event"). Condition independent draws
`Z_j ∼ μ_j` to sum to zero: `ν` is the conditioned law, `orig` the original product law and
`ρ` the return probability, at cost `d = -log ρ`. Let `L` be any deterministic record of the
tuple, `m(l) = ν(L = l)` and `D(l) = D(ν(· | L = l) ‖ orig)`. At each record with
`m(l) > 0` the divergence is `D(l) = -log(ρ m(l))`, and the mean divergence is
`𝔼 D(L) = d + H(L)`. If at the record `l` the conditioned law lies in the cosets `x_j + B`
for the entries `j` of any subset `S`, then `D(l) ≥ -log ∏_{j ∈ S} μ_j(x_j + B)`, the
negative log of the original product probability of these coset restrictions. -/
@[expose] def recordCost : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (t : ℕ) (μ : Fin t → Law G),
    let orig : (Fin t → G) → ℝ := fun w => ∏ j, (μ j).mass (w j)
    let ρ : ℝ := ∑ w : Fin t → G, if ∑ j, w j = 0 then orig w else 0
    ∀ ν : Law (Fin t → G), (∀ z, ν.mass z = (if ∑ j, z j = 0 then orig z else 0) / ρ) →
    ∀ (α : Type) (L : (Fin t → G) → α),
      let m : α → ℝ := fun l => ∑ w, if L w = l then ν.mass w else 0
      let D : α → ℝ := fun l => ∑ w, (if L w = l then ν.mass w else 0) / m l *
        (bits ((if L w = l then ν.mass w else 0) / m l) - bits (orig w))
      (∀ l, 0 < m l → D l = -bits (ρ * m l)) ∧
      (∑ z, ν.mass z * D (L z) = -bits ρ + recordEntropy ν (fun z w => L z = L w)) ∧
      ∀ l, 0 < m l → ∀ (B : AddSubgroup G) (S : Finset (Fin t)) (x : Fin t → G),
        (∀ w, L w = l → 0 < ν.mass w → ∀ j ∈ S, w j - x j ∈ B) →
        -bits (∏ j ∈ S, cosetMass (μ j) B (x j)) ≤ D l

/-- Equation `rect` (Section 3). For `q ≥ 2`, `t ≥ 1` and laws `p_j` on a group with
`qG = 0`, condition independent differences `Z_j ∼ μ_j`, `μ_j(z) = ∑_x p_j(x) p_j(x - z)`, to
sum to zero: `ν` is the conditioned law, at cost `d = -log ρ` with `ρ = (μ_1 * ⋯ * μ_t)(0)`.
Thm. 2.1 applied to the returned tuple `Z` gives a subgroup `B = B(Z)` whose record
`L = (B, q_B Z)` satisfies `𝔼 ∑_j H₂(q_B X_j) ≤ d + H(L)` with the original laws of the `X_j`,
`𝔼 log |B| ≤ (1 + η)(q - 1)d` and `H(L) ≤ C q³ (q - 1)d / η`. -/
@[expose] def rect : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Fin t → Law F) (η : ℝ), 0 < η → η ≤ 1 →
    let μ : Fin t → F → ℝ := fun j z => ∑ x, (p j).mass x * (p j).mass (x - z)
    let ρ : ℝ := ∑ w : Fin t → F, if ∑ j, w j = 0 then ∏ j, μ j (w j) else 0
    let d : ℝ := -bits ρ
    ∀ ν : Law (Fin t → F),
    (∀ z, ν.mass z = (if ∑ j, z j = 0 then ∏ j, μ j (z j) else 0) / ρ) →
    ∃ B : (Fin t → F) → AddSubgroup F,
      let HL : ℝ := recordEntropy ν (fun x y => B x = B y ∧ ∀ j, x j - y j ∈ B x)
      (∑ z, ν.mass z * ∑ j, collision (p j) (B z) ≤ d + HL) ∧
      (∑ z, ν.mass z * logSize (B z) ≤ (1 + η) * (((q : ℝ) - 1) * d)) ∧
      HL ≤ C * (q : ℝ) ^ 3 * (((q : ℝ) - 1) * d) / η

end ApproximateDuality.Return

/-! # Statements for the spectral estimates of Section 8

Five claims of the rate section, each written as one proposition over the reviewed
vocabulary of `ApproximateDuality`:
* `lemNine` is `lem:nine`,
* `lemRel` is `lem:rel`,
* `tilt` is the tilted-law step inside the argument for `lem:rel` (coset bound and `M₈`),
* `lemSpec` is `lem:spec`,
* `fourierSum` is the Fourier sum in the argument for `thm:rate`, without extra bits.

Conventions. All logarithms are in bits, and `n = bits |G|` is the log size of the group.
For a list `X₁, …, X_k` of laws on `G` and `s ≥ 1`, the least cost `M_s` is the minimum over
subgroups `B ≤ G` of `logSize B + s ∑ᵢ collision Xᵢ B`. It enters as `IsLeast` of the range
of this cost. Collision entropy is `H₂(X) = -bits ∑_z X(z)²`, and `collision X B` is the
collision entropy of the projection of `X` to `G/B`. The sum law `P` of the list has masses
`sumMass p`, and `t` independent repetitions of the whole list have masses
`repeatedMass p t`. A perfect pairing `e : G → D → ℂ` identifies `D` with the dual group,
and `e x y` is the character value `y(x)`. Laws on the dual group are given through
equations for their masses. -/

namespace ApproximateDuality.Spectral

/-- `lem:nine`. There is an absolute `C₀ ≥ 1` with the following property. Let `q ≥ 2` kill
`F`, let `X₁, …, X_k` (`k ≥ 1`) be laws on `F`, let `s ≥ 1`, and let `M` be the least cost
`M_s`. Then for every integer `t ≥ q^{C₀} s` the sum `P^{*t}` of `t` independent
repetitions of the list has collision entropy `H₂(P^{*t}) ≥ 0.9 M_s`. -/
@[expose] def lemNine : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F],
    (∀ x : F, q • x = 0) → ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law F) (s M : ℝ), 1 ≤ s →
    IsLeast (Set.range fun B : AddSubgroup F => logSize B + s * ∑ i, collision (p i) B) M →
    ∀ t : ℕ, (q : ℝ) ^ C * s ≤ t →
      9 / 10 * M ≤ -bits (∑ z, repeatedMass p t z ^ 2)

/-- `lem:rel`. There is an absolute `C₃ ≥ 1` with the following property. Let `q ≥ 2` kill
`F`, put `r = bits |F|`, and let `Y` be a law on `F` spread with parameter `β`,
`0 < β ≤ 1`: its projection to every quotient `F/B`, of log size `r - logSize B`, has
collision entropy `collision Y B ≥ β (r - logSize B)`. Then for every integer `t ≥ q^{C₃}/β`
the sum `tY` of `t` independent copies of `Y` satisfies `r - H₂(tY) ≤ (r - H₂(Y))/4`. -/
@[expose] def lemRel : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F],
    (∀ x : F, q • x = 0) → ∀ (Y : Law F) (β : ℝ), 0 < β → β ≤ 1 →
    let r := bits (Fintype.card F)
    (∀ B : AddSubgroup F, β * (r - logSize B) ≤ collision Y B) →
    ∀ t : ℕ, (q : ℝ) ^ C / β ≤ t →
      r - -bits (∑ z, sumMass (fun _ : Fin t => Y) z ^ 2) ≤ (r - -bits (∑ z, Y.mass z ^ 2)) / 4

/-- Claim `tilt`, the tilted-law step inside the argument for `lem:rel`. Let `e` be a perfect
pairing of `G` with `D`, put `r = bits |G|`, and let `P` be a law on `G` spread with
parameter `0.9`: `collision P B ≥ 0.9 (r - logSize B)` for every `B ≤ G`. Write
`φ(y) = |E_{x∼P} e x y|` for the absolute Fourier coefficients.
* Coset bound: every coset `y₀ + V` of a subgroup `V ≤ D` of log size `v` carries
  `∑_{y ∈ y₀ + V} φ(y)² ≤ 2^{v/10}`.
* Tilted law: let `R ≥ 1`, `N_R = ∑_y φ(y)^{2R}` and let `r - H₂(P)` be the deficit.
  If `bits N_R` is at least a quarter of the deficit, then the law `T` on `D` with masses
  `φ(y)^{2R}/N_R` has `M₈ ≥ 2 (r - H₂(P))` for the one-entry list `T` with `s = 8`, that is
  `logSize V + 8 collision T V ≥ 2 (r - H₂(P))` for every subgroup `V ≤ D`. -/
@[expose] def tilt : Prop :=
  ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D] (e : G → D → ℂ),
    perfect e → ∀ P : Law G,
    let r := bits (Fintype.card G)
    let φ (y : D) : ℝ := ‖∑ x, (P.mass x : ℂ) * e x y‖
    (∀ B : AddSubgroup G, 9 / 10 * (r - logSize B) ≤ collision P B) →
    (∀ (V : AddSubgroup D) (y₀ : D),
      (∑ y, if y - y₀ ∈ V then φ y ^ 2 else 0) ≤ (2 : ℝ) ^ (logSize V / 10)) ∧
    ∀ R : ℕ, 1 ≤ R →
      let deficit := r - -bits (∑ x, P.mass x ^ 2)
      deficit / 4 ≤ bits (∑ y, φ y ^ (2 * R)) →
      ∀ T : Law D, (∀ y, T.mass y = φ y ^ (2 * R) / ∑ w, φ w ^ (2 * R)) →
      ∀ V : AddSubgroup D, 2 * deficit ≤ logSize V + 8 * collision T V

/-- `lem:spec`. There is an absolute `C₅ ≥ 1` with the following property. Let `q ≥ 2` kill
`G`, let `e` be a perfect pairing of `G` with `D`, let `X₁, …, X_k` (`k ≥ 1`) be laws on `G`
with sum law `P`, let `s ≥ 1`, and let `M` be the least cost `M_s`. For a weight `f` of
modulus at most one put `F(y) = E_{x∼P} f(x) e x y`. Then for `u > 0` and `K = q^{C₅} s u`
the spectrum `{y : |F(y)| ≥ 2^{-u}}` has at most `2^{n - M_s + C₅ K log(2 + M_s/K)}`
points, where `n = bits |G|`. -/
@[expose] def lemSpec : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law G) (s M : ℝ), 1 ≤ s →
    IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) M →
    ∀ f : G → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ u : ℝ, 0 < u →
      let coeff (y : D) : ℂ := ∑ x, (sumMass p x : ℂ) * f x * e x y
      let K := (q : ℝ) ^ C * s * u
      ((Finset.univ.filter fun y => (2 : ℝ) ^ (-u) ≤ ‖coeff y‖).card : ℝ) ≤
        (2 : ℝ) ^ (bits (Fintype.card G) - M + C * K * bits (2 + M / K))

/-- Claim `fourier-sum`, integrating the spectrum estimate in the argument for `thm:rate`.
There is an absolute `C ≥ 1` with the following property. Let `q ≥ 2` kill `G`, let `e` be
a perfect pairing of `G` with `D`, let `X₁, …, X_k` (`k ≥ 1`) be laws on `G` with sum law
`P`, let `s ≥ 1`, and let `M` be the least cost `M_s`. Take the weight `f = 1`, so that
`F(y) = E_{x∼P} e x y`, and put `T = t/(q^C s)`. If `T ≥ 8 C`, then
`∑_y |F(y)|^t ≤ 2^{n - M_s + 8 C M_s 2^{-T/(2C)}}`, where `n = bits |G|`. There are no
extra bits. In the notation of the claim `C₅ = C`, `C' = 8 C`, `c = 1/(2C)`, and `T` is
large enough once `T ≥ 8 C`. -/
@[expose] def fourierSum : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law G) (s M : ℝ), 1 ≤ s →
    IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) M →
    ∀ t : ℕ,
      let T := (t : ℝ) / ((q : ℝ) ^ C * s)
      8 * C ≤ T →
      ∑ y, ‖∑ x, (sumMass p x : ℂ) * e x y‖ ^ t ≤
        (2 : ℝ) ^ (bits (Fintype.card G) - M + 8 * C * M * (2 : ℝ) ^ (-(T / (2 * C))))

end ApproximateDuality.Spectral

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

/-- Claim `bsg`, equation (bsg). For random variables `U, V` on a finite sample space, possibly
dependent, and `S = U - V`, the mean over `S` of the defect of the conditional law of `U` given
`S` is at most `6 I(U;V) + 4 H(S) - 2 H(U) - 2 H(V)`. Here `P s` is the conditional law of `U`
given `S = s` whenever this event has positive probability. -/
@[expose] def bsgClaim : Prop :=
  ∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (p : Law Ω) (U V : Ω → G)
    (P : G → Law G),
    (∀ s g, 0 < (∑ x, if U x - V x = s then p.mass x else 0) →
      (P s).mass g = (∑ x, if U x = g ∧ U x - V x = s then p.mass x else 0) /
        ∑ x, if U x - V x = s then p.mass x else 0) →
    let HU := recordEntropy p (fun x y => U x = U y)
    let HV := recordEntropy p (fun x y => V x = V y)
    let HUV := recordEntropy p (fun x y => (U x, V x) = (U y, V y))
    let HS := recordEntropy p (fun x y => U x - V x = U y - V y)
    ∑ x, p.mass x * (differenceEntropy (P (U x - V x)) - quotientEntropy (P (U x - V x)) ⊥) ≤
      6 * (HU + HV - HUV) + 4 * HS - 2 * HU - 2 * HV

/-- Claim `move`, equation (move). For random variables `U, V`, possibly dependent, and a fixed
subgroup `B`, `H(q_B V) ≤ H(U + V) - H(U) + H(q_B U) + I(U;V)`. -/
@[expose] def moveClaim : Prop :=
  ∀ (Ω G : Type) [Fintype Ω] [AddCommGroup G] (p : Law Ω) (U V : Ω → G) (B : AddSubgroup G),
    let HU := recordEntropy p (fun x y => U x = U y)
    let HV := recordEntropy p (fun x y => V x = V y)
    let HUV := recordEntropy p (fun x y => (U x, V x) = (U y, V y))
    recordEntropy p (fun x y => V x - V y ∈ B) ≤
      recordEntropy p (fun x y => U x + V x = U y + V y) - HU +
        recordEntropy p (fun x y => U x - U y ∈ B) + (HU + HV - HUV)

/-- Claim `reveal`. Reveal the pair `L = (T_v, T_z)` and use the zero subgroup. The tuple
conditioned on `L` has mean parameter `h' = E_w H(T_w | L)`, computed from the conditional laws
`P v z ℓ` of `Z` given `L = ℓ`. Averaged over `v, z`, the label entropy is at most `2h`,
`E h' = h - j - j'`, and `E h' ≤ (1 - δ) h` whenever `j ≥ δh` or `j' ≥ δh`. -/
@[expose] def revealClaim : Prop :=
  ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
    (∀ x : G, q • x = 0) → ∀ p : Law (Fin t → G),
    let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
    let N : ℝ := (q : ℝ) ^ t
    let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
    let j := (∑ z, ∑ w, (recordEntropy p (fun x y => T z x = T z y) +
      recordEntropy p (fun x y => T w x = T w y) -
      recordEntropy p (fun x y => (T z x, T w x) = (T z y, T w y)))) / N ^ 2
    let j' := (∑ v, ∑ z, ∑ w, (recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) +
      recordEntropy p (fun x y => (T v x, T w x) = (T v y, T w y)) -
      recordEntropy p (fun x y => (T v x, T z x, T w x) = (T v y, T z y, T w y)) -
      recordEntropy p (fun x y => T v x = T v y))) / N ^ 3
    ∀ P : (Fin t → Fin q) → (Fin t → Fin q) → G × G → Law (Fin t → G),
      (∀ v z ℓ x, 0 < (∑ y, if (T v y, T z y) = ℓ then p.mass y else 0) →
        (P v z ℓ).mass x = (if (T v x, T z x) = ℓ then p.mass x else 0) /
          ∑ y, if (T v y, T z y) = ℓ then p.mass y else 0) →
      let h' (v z : Fin t → Fin q) := ∑ x, p.mass x *
        ((∑ w, recordEntropy (P v z (T v x, T z x)) (fun a b => T w a = T w b)) / N)
      (∑ v, ∑ z, recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y))) / N ^ 2 ≤
          2 * h ∧
        (∑ v, ∑ z, h' v z) / N ^ 2 = h - j - j' ∧
        ∀ δ : ℝ, δ * h ≤ j ∨ δ * h ≤ j' → (∑ v, ∑ z, h' v z) / N ^ 2 ≤ (1 - δ) * h

/-- Claim `common`. Apply (bsg) with `U = T_z`, `V = T_{z-v}`, `S = T_v`. Let `P v z s` be the
conditional law of `T_z` given `T_v = s` and `Q v s` the conditional law of `Z` given `T_v = s`.
With `A = C q^3`, choose `B v z s` for `P v z s`. Averaged over
`v, z`: the mean defect of `P v z T_v` is at most `6j`, `H(q_B T_z | T_v) ≤ 6Aj` and the expected
log order of `B` is at most `h + 6Aj`. The tuple conditioned on `T_v` in the quotient by `B` has
mean parameter `h' = E_w H(q_B T_w | T_v)` with `E h' ≤ 6Aj + j'`, hence `E h' ≤ 7Aδh` when
`j, j' ≤ δh`. -/
@[expose] def commonClaim : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
    (∀ x : G, q • x = 0) → ∀ p : Law (Fin t → G),
    let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
    let N : ℝ := (q : ℝ) ^ t
    let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
    let j := (∑ z, ∑ w, (recordEntropy p (fun x y => T z x = T z y) +
      recordEntropy p (fun x y => T w x = T w y) -
      recordEntropy p (fun x y => (T z x, T w x) = (T z y, T w y)))) / N ^ 2
    let j' := (∑ v, ∑ z, ∑ w, (recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) +
      recordEntropy p (fun x y => (T v x, T w x) = (T v y, T w y)) -
      recordEntropy p (fun x y => (T v x, T z x, T w x) = (T v y, T z y, T w y)) -
      recordEntropy p (fun x y => T v x = T v y))) / N ^ 3
    let PT (v : Fin t → Fin q) (s : G) : ℝ := ∑ y, if T v y = s then p.mass y else 0
    let A := C * (q : ℝ) ^ 3
    ∀ (P : (Fin t → Fin q) → (Fin t → Fin q) → G → Law G)
      (Q : (Fin t → Fin q) → G → Law (Fin t → G)),
      (∀ v z s g, 0 < PT v s →
        (P v z s).mass g = (∑ y, if T z y = g ∧ T v y = s then p.mass y else 0) / PT v s) →
      (∀ v s x, 0 < PT v s → (Q v s).mass x = (if T v x = s then p.mass x else 0) / PT v s) →
      ∃ B : (Fin t → Fin q) → (Fin t → Fin q) → G → AddSubgroup G,
      (∀ v z s, 0 < PT v s →
        quotientEntropy (P v z s) (B v z s) ≤
          A * (differenceEntropy (P v z s) - quotientEntropy (P v z s) ⊥) ∧
        logSize (B v z s) ≤ quotientEntropy (P v z s) ⊥ +
          A * (differenceEntropy (P v z s) - quotientEntropy (P v z s) ⊥)) ∧
      let h' (v z : Fin t → Fin q) := ∑ x, p.mass x *
        ((∑ w, recordEntropy (Q v (T v x)) (fun a b => T w a - T w b ∈ B v z (T v x))) / N)
      (∑ v, ∑ z, ∑ x, p.mass x * (differenceEntropy (P v z (T v x)) -
          quotientEntropy (P v z (T v x)) ⊥)) / N ^ 2 ≤ 6 * j ∧
        (∑ v, ∑ z, ∑ x, p.mass x * quotientEntropy (P v z (T v x)) (B v z (T v x))) / N ^ 2 ≤
          6 * A * j ∧
        (∑ v, ∑ z, ∑ x, p.mass x * logSize (B v z (T v x))) / N ^ 2 ≤ h + 6 * A * j ∧
        (∑ v, ∑ z, h' v z) / N ^ 2 ≤ 6 * A * j + j' ∧
        ∀ δ : ℝ, j ≤ δ * h → j' ≤ δ * h → (∑ v, ∑ z, h' v z) / N ^ 2 ≤ 7 * A * δ * h

/-- Claim `fix`, fixing the coefficients. For a constant `C ≥ 1` as in (2.1), put
`A = C q^3` and `δ = η / (100 A)`. Then `H(T_v) ≤ 2h` for every `v`, so both candidate labels
`(T_v, T_z)` and `T_v` have entropy at most `4h`, and some label `L` of the tuple with a
subgroup `B(L)` satisfies `H(L) ≤ 4h`, `E log|B| + (1 + η) h' ≤ (1 + η) h` and
`h' ≤ (1 - δ) h`. Here `h' = E_w H(q_B T_w | L)` is computed from the conditional laws `Q ℓ`
of `Z` given `L = ℓ`. -/
@[expose] def fixClaim : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    (∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ P : Law F, ∃ H : AddSubgroup F,
        quotientEntropy P H ≤ C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥) ∧
        logSize H ≤ quotientEntropy P ⊥ +
          C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥)) ∧
    ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
      (∀ x : G, q • x = 0) → ∀ (p : Law (Fin t → G)) (η : ℝ), 0 < η → η ≤ 1 →
      let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
      let N : ℝ := (q : ℝ) ^ t
      let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
      let δ := η / (100 * (C * (q : ℝ) ^ 3))
      (∀ v, recordEntropy p (fun x y => T v x = T v y) ≤ 2 * h) ∧
      (∀ v z, recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) ≤ 4 * h) ∧
      ∃ (β : Type) (L : (Fin t → G) → β) (B : β → AddSubgroup G),
        linearLabel q id L ∧ recordEntropy p (fun x y => L x = L y) ≤ 4 * h ∧
        ∀ Q : β → Law (Fin t → G),
          (∀ ℓ x, 0 < (∑ y, if L y = ℓ then p.mass y else 0) →
            (Q ℓ).mass x = (if L x = ℓ then p.mass x else 0) /
              ∑ y, if L y = ℓ then p.mass y else 0) →
          let h' := ∑ x, p.mass x *
            ((∑ w, recordEntropy (Q (L x)) (fun a b => T w a - T w b ∈ B (L x))) / N)
          (∑ x, p.mass x * logSize (B (L x))) + (1 + η) * h' ≤ (1 + η) * h ∧
            h' ≤ (1 - δ) * h

/-- Claim `iteration`. For a constant `C ≥ 1` as in (2.1), put `A = C q^3` and
`δ = η / (100 A)`. The descent terminates with a subgroup `B(Z)` chosen deterministically from
the tuple whose expected log size is at most `(1 + η) h`. The path of labels, represented
by its fibre, determines `B` and all projected coordinates on support. Both the path entropy
and the entropy of this record are at most `4h / δ`. -/
@[expose] def iterationClaim : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    (∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ P : Law F, ∃ H : AddSubgroup F,
        quotientEntropy P H ≤ C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥) ∧
        logSize H ≤ quotientEntropy P ⊥ +
          C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥)) ∧
    ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
      (∀ x : G, q • x = 0) → ∀ (p : Law (Fin t → G)) (η : ℝ), 0 < η → η ≤ 1 →
      let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
      let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / (q : ℝ) ^ t
      let δ := η / (100 * (C * (q : ℝ) ^ 3))
      ∃ B : (Fin t → G) → AddSubgroup G,
        (∑ x, p.mass x * logSize (B x)) ≤ (1 + η) * h ∧
        ∃ path : (Fin t → G) → (Fin t → G) → Prop,
          (∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → path x = path y →
            B x = B y ∧ ∀ i, x i - y i ∈ B x) ∧
          (∃ u, History q p id B path u ∧ ∀ i, u i ≤ (1 - δ) ^ i * h) ∧
          recordEntropy p (fun x y => path x = path y) ≤ 4 * h / δ ∧
          recordEntropy p (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) ≤ 4 * h / δ

/-- Claim `signs`. For any law `p` on a finite abelian group, the sum of `t` independent draws
with fixed signs (the draws marked by `neg` are negated) has the same collision entropy as the
unsigned sum. -/
@[expose] def signsClaim : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (p : Law G) (t : ℕ) (neg : Fin t → Bool),
    -bits (∑ z, (∑ x : Fin t → G, if (∑ i, if neg i then -x i else x i) = z then
      ∏ i, p.mass (x i) else 0) ^ 2) = -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)

/-- Claim `signed`. There is an absolute exponent `C₀` (that of Lemma 4.1) with
the following property. For a group killed by `q ≥ 2`, of log order `n`, and a law of slope at
least `α > 0`, every sum of `t ≥ q^C₀ / α` independent copies with fixed signs has collision
entropy at least `0.9 n`. Slope at least `α` means that every coset of every subgroup `B` has
mass at most `[G : B]^(-α)`. -/
@[expose] def signedClaim : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ x : G, q • x = 0) →
    ∀ (p : Law G) (α : ℝ), 0 < α →
    (∀ (B : AddSubgroup G) (x : G), cosetMass p B x ≤ (B.index : ℝ) ^ (-α)) →
    ∀ t : ℕ, (q : ℝ) ^ C₀ / α ≤ t → ∀ neg : Fin t → Bool,
      9 / 10 * bits (Fintype.card G) ≤
        -bits (∑ z, (∑ x : Fin t → G, if (∑ i, if neg i then -x i else x i) = z then
          ∏ i, p.mass (x i) else 0) ^ 2)

end ApproximateDuality.Tuple
