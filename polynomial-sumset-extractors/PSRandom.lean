module

public import PSAdaptive

/-! Coefficient tests and finite counts for random restrictions to a coordinate suffix. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n d h : ℕ}

/-- The degree-`d + 1` coefficient on `A`, extended by zero to sets of other sizes. -/
@[expose] def suffixTopCoeff (f : Coeff n (d + 1)) (A : Finset (Fin n)) : F :=
  if e : A.card = d + 1 then f ⟨A, e.le⟩ else 0

/-- Prefix shifts that kill the linear parts of all degree-`d` coefficients on `S`. -/
@[expose] def suffixKernel (f : Coeff n (d + 1)) (S : Finset (Fin n)) : Finset (V n) :=
  Finset.univ.filter fun z =>
    (∀ i ∈ S, z i = 0) ∧ ∀ J ∈ S.powersetCard d,
      ∑ i ∈ Sᶜ, suffixTopCoeff f (insert i J) * z i = 0

/-- For a `(d - 1)`-subset `J` of `S`, the polar form of its residual coefficient
evaluated at the prefix shift `z` and the unit vector at `i`. Suffix entries vanish. -/
@[expose] def suffixPolar (f : Coeff n (d + 1)) (S J : Finset (Fin n)) (z : V n)
    (i : Fin n) : F :=
  if i ∈ S then 0 else
    ∑ k ∈ Sᶜ.erase i, suffixTopCoeff f (insert i (insert k J)) * z k

/-- Rows index shifts and suffix monomials. Columns index the coordinates in `U`. -/
@[expose] def suffixPolarMatrix (f : Coeff n (d + 1)) (S : Finset (Fin n)) (z : Fin h → V n)
    (W : Finset (Finset (Fin n))) (U : Finset (Fin n)) : Matrix (Fin h × ↥W) ↥U F :=
  Matrix.of fun r i => suffixPolar f S r.2.val (z r.1) i.val

/-- For `d ≥ 2`, an internal top monomial through each suffix variable forces dependence
on every such variable. A collision kills the degree-`d` tests. For each shift and each
degree-`d - 1` monomial, all colliding inputs satisfy one common affine equation. -/
@[expose] def SuffixCoefficientTests : Prop :=
  ∀ (n d : ℕ), 2 ≤ d → ∀ f : Coeff n (d + 1),
    (∀ t : ℕ, (∀ S : Finset (Fin n), S.card = t → ∀ i ∈ S,
      ∃ J ∈ (S.erase i).powersetCard d, suffixTopCoeff f (insert i J) ≠ 0) →
        SuffixDependence t (eval f)) ∧
    ∀ S : Finset (Fin n), (∀ x, collisionShifts (eval f) S x ⊆ suffixKernel f S) ∧
      ∀ (z : V n), ∀ J ∈ S.powersetCard (d - 1), ∃ c : F,
        ∀ x, z ∈ collisionShifts (eval f) S x → ∑ i, suffixPolar f S J z i * x i = c

/-- For `h` independent prefix shifts, one set of `h` pivots works for all choices of
degree-`d - 1` suffix monomials and all prefix columns outside the pivots. Requiring all
shifts in the kernel and prescribing the polar matrix costs one bit per test and entry.
Empty row and column sets give the count for the kernel alone. -/
@[expose] def ShiftCoefficientCount : Prop :=
  ∀ (n d h : ℕ), 2 ≤ d → ∀ (S : Finset (Fin n)) (z : Fin h → V n),
    (∀ j, ∀ i ∈ S, z j i = 0) → LinearIndependent F z →
    ∃ P ⊆ Sᶜ, P.card = h ∧
      ∀ W ⊆ S.powersetCard (d - 1), ∀ U ⊆ Sᶜ, Disjoint U P →
        ∀ M : Matrix (Fin h × ↥W) ↥U F,
          Nat.card {f : Coeff n (d + 1) //
            (∀ j, z j ∈ suffixKernel f S) ∧ suffixPolarMatrix f S z W U = M} *
            2 ^ (h * S.card.choose d + h * W.card * U.card) = Fintype.card (Coeff n (d + 1))

/-- For `t ≥ 6`, a uniform binary matrix with `6t` rows and at least `7t - 6` columns
has rank below `5t` with probability at most two to the power `-t(t - 6)`. -/
@[expose] def PolarRankTail : Prop :=
  ∀ t : ℕ, 6 ≤ t → ∀ (α β : Type) [Fintype α] [Fintype β],
    Fintype.card α = 6 * t → 7 * t ≤ Fintype.card β + 6 →
      Rare (fun M : Matrix α β F => M.rank < 5 * t) (t * (t - 6))

/-- For fixed `d ≥ 2`, let `t` exceed the integer part of the `d`th root of
`d! * n` by `d`. Eventually the three binomial counts suffice for the coefficient tests
and `t * (t / 100)` bits cover all pairs of coordinate sets with `⌊G²/400⌋ + 2` bits to spare. -/
@[expose] def AdaptiveRestrictionScale : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : ℕ, G ^ d ≤ d.factorial * n → d.factorial * n < (G + 1) ^ d →
    let t := G + d
    100 ≤ t ∧ 8 * t ≤ n ∧ n ≤ t.choose d ∧ t ≤ t.choose (d - 1) ∧
      t * (t / 100) ≤ (t - 1).choose d ∧
      n ^ (9 * t) * 2 ^ (G ^ 2 / 400 + 2) ≤ 2 ^ (t * (t / 100))

end PolynomialSums
