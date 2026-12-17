module

public import PolynomialSums

/-! Residual functions and the size of adaptive read-once coordinate programs. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ}

/-- All inputs that agree with `a` outside the free coordinates `T`. -/
@[expose] def inputCube (T : Finset (Fin n)) (a : V n) : Finset (V n) :=
  Finset.univ.filter fun x => ∀ i ∉ T, x i = a i

/-- Each restriction to `t` free coordinates depends on every free coordinate. -/
@[expose] def SuffixDependence (t : ℕ) (u : V n → F) : Prop :=
  ∀ S : Finset (Fin n), S.card = t → ∀ a : V n, ∀ i ∈ S,
    ∃ x ∈ inputCube S a, u (x + Pi.single i 1) ≠ u x

/-- Shifts of the prefix outside `S` that preserve the entire residual function at `x`.
These shifts include zero and count each prefix with that residual exactly once. -/
@[expose] def collisionShifts (u : V n → F) (S : Finset (Fin n)) (x : V n) : Finset (V n) :=
  Finset.univ.filter fun z =>
    (∀ i ∈ S, z i = 0) ∧ ∀ y ∈ inputCube S x, u (y + z) = u y

/-- With any `8 * t` coordinates free, at most half the inputs admit a suffix of size
`t` among those coordinates for which more than 32 prefixes share their residual. -/
@[expose] def BadPrefixBound (t : ℕ) (u : V n → F) : Prop :=
  ∀ T : Finset (Fin n), T.card = 8 * t → ∀ a : V n,
    2 * ((inputCube T a).filter fun x =>
      ∃ S ⊆ T, S.card = t ∧ 32 < (collisionShifts u S x).card).card ≤ 2 ^ (8 * t)

/-- For each suffix `S` of size `t`, one set of size at most `2 ^ (t / 100)` contains
all collision shifts across all prefixes. Any six independent shifts in this set preserve
the residual together on at most `2 ^ (3 * t)` inputs per cube of `8 * t` free bits including `S`.
The count includes all `2 ^ t` suffix completions of each successful prefix. -/
@[expose] def SixShiftBound (t : ℕ) (u : V n → F) : Prop :=
  ∀ S : Finset (Fin n), S.card = t →
    ∃ K : Finset (V n), K.card ≤ 2 ^ (t / 100) ∧
      (∀ x, collisionShifts u S x ⊆ K) ∧
      ∀ T : Finset (Fin n), S ⊆ T → T.card = 8 * t →
        ∀ z : Fin 6 → V n, (∀ j, z j ∈ K) → LinearIndependent F z →
          ∀ a : V n, ((inputCube T a).filter fun x =>
            ∀ j, z j ∈ collisionShifts u S x).card ≤ 2 ^ (3 * t)

/-- For `1 ≤ t` and `8 * t ≤ n`, dependence on every suffix bit and the bound on
prefix multiplicity force at least `2 ^ n / 2 ^ (t + 6)` internal vertices. -/
@[expose] def AdaptiveProgramCount : Prop :=
  ∀ (n t : ℕ) (u : V n → F), 1 ≤ t → 8 * t ≤ n →
    SuffixDependence t u → BadPrefixBound t u →
    ∀ (s : ℕ) (P : Program n s), P.IsCoordinate → P.run = u → 2 ^ n ≤ s * 2 ^ (t + 6)

/-- For `t ≥ 2`, the six-shift estimate bounds the fraction of inputs with more
than 32 matching prefixes, even when the suffix can depend on the input. -/
@[expose] def AdaptivePrefixCount : Prop :=
  ∀ (n t : ℕ) (u : V n → F), 2 ≤ t → SixShiftBound t u → BadPrefixBound t u

/-- For fixed `d ≥ 2`, let `G` be the integer part of the `d`th root of `d! * n`.
For large `n`, at `t = G + d` the probability that either uniform restriction
property fails is at most two to the power minus `⌊G²/400⌋`. -/
@[expose] def TypicalAdaptiveRestrictions : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : ℕ, G ^ d ≤ d.factorial * n → d.factorial * n < (G + 1) ^ d →
    let t := G + d
    8 * t ≤ n ∧ Rare (fun f : Coeff n (d + 1) =>
      ¬ (SuffixDependence t (eval f) ∧ SixShiftBound t (eval f))) (G ^ 2 / 400)

end PolynomialSums
