module

public import PolynomialSums
public import Mathlib.Basic.Real.Basic

/-! Sampling a grid of sums and interpolating on its indexed cells. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- The common projection has one block of m bits per row or column label coordinate. -/
abbrev GridLabel (i j m : ℕ) := (Fin i → V m) × (Fin j → V m)

/-- Each block has a single one at the position specified by the key. -/
@[expose] def gridOneHot {i m : ℕ} (u : Fin i → Fin m) : Fin i → V m :=
  fun k => Pi.single (u k) 1

/-- Uniform mean on a finite set, with value zero for the empty set. -/
@[expose] def gridMean {ι : Type} (S : Finset ι) (g : ι → ℝ) : ℝ :=
  (∑ x ∈ S, g x) / (S.card : ℝ)

/-- Every subset of linear span dimension at most p has relative mass below 2⁻ᴸ. -/
@[expose] def GridSpread {n : ℕ} (p L : ℕ) (A : Finset (V n)) : Prop :=
  ∀ U ⊆ A, spanDim (U : Set (V n)) ≤ p → U.card * 2 ^ L < A.card

/-- Each fiber count differs from its uniform value by at most a fraction 2⁻ᵉ / 8. -/
@[expose] def GridRegular {n i j m : ℕ} (e : ℕ) (A : Finset (V n))
    (π : V n →ₗ[F] GridLabel i j m) : Prop :=
  ∀ z, |(2 : ℝ) ^ ((i + j) * m) * (A.filter fun x => π x = z).card - A.card| ≤
    (A.card : ℝ) / (8 * 2 ^ e)

/-- One linear projection gives regular fibers on both sets. -/
@[expose] def GridProjection : Prop :=
  ∀ n i j m e : ℕ, ∀ A B : Finset (V n),
    2 ^ (2 * ((i + j) * m) + 2 * e + 12) ≤ A.card →
    2 ^ (2 * ((i + j) * m) + 2 * e + 12) ≤ B.card →
    ∃ π : V n →ₗ[F] GridLabel i j m, GridRegular e A π ∧ GridRegular e B π

/-- In one fiber, choose high scoring points that extend each fixed group independently.
For rows the single fixed group is empty. For columns the fixed groups are the rows. -/
@[expose] def GridGreedy : Prop :=
  ∀ {κ : Type} [Fintype κ] [Nonempty κ] (n a r p H e : ℕ), a + r ≤ p →
    Fintype.card κ * 2 ^ (e + 3) ≤ 2 ^ H →
    ∀ (S : Finset (V n)) (U : κ → Fin a → V n) (g : V n → ℝ),
      GridSpread p H S → (∀ b, LinearIndependent F (U b)) → (∀ x ∈ S, |g x| ≤ 1) →
      ∃ X : Fin r → V n, (∀ k, X k ∈ S) ∧
        (∀ b, LinearIndependent F (Sum.elim (U b) X)) ∧
        ∀ k, gridMean S g - 1 / (4 * (2 : ℝ) ^ e) ≤ g (X k)

/-- Translate the prescribed labels together and choose one group per label.
The score loss is for the whole list, independent of the number of points. -/
@[expose] def GridSelect : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (n i j m a r p L e : ℕ), 1 ≤ r → a + r ≤ p →
    Fintype.card κ * 2 ^ (2 * ((i + j) * m) + 2 * e + 12) ≤ 2 ^ L →
    ∀ (A : Finset (V n)) (π : V n →ₗ[F] GridLabel i j m) (offset : ι → GridLabel i j m)
      (U : κ → Fin a → V n) (g : V n → ℝ),
      GridSpread p L A → GridRegular e A π → (∀ b, LinearIndependent F (U b)) →
      (∀ x ∈ A, |g x| ≤ 1) →
      ∃ (α : GridLabel i j m) (X : ι → Fin r → V n),
        (∀ u k, X u k ∈ A) ∧ (∀ u k, π (X u k) = α + offset u) ∧
        (∀ u b, LinearIndependent F (Sum.elim (U b) (X u))) ∧
        gridMean A g - 1 / (2 : ℝ) ^ e ≤
          gridMean Finset.univ (fun t : ι × Fin r => g (X t.1 t.2))

/-- Every binary table on the indexed cells is an evaluation table on the sums. -/
@[expose] def GridIndependent {n : ℕ} {ι κ : Type} (D : ℕ) (X : ι → V n) (Y : κ → V n) : Prop :=
  Function.Surjective (fun f : Coeff n D => fun t : ι × κ => eval f (X t.1 + Y t.2))

/-- One affine factor per block selects a pair of groups. Two linear factors select a cell. -/
@[expose] def GridInterpolate : Prop :=
  ∀ n d i j m r s : ℕ, i + j = d →
    ∀ (π : V n →ₗ[F] GridLabel i j m) (α β : GridLabel i j m)
      (X : (Fin i → Fin m) → Fin r → V n) (Y : (Fin j → Fin m) → Fin s → V n),
      (∀ u k, π (X u k) = α + (gridOneHot u, 0)) →
      (∀ v l, π (Y v l) = β + (0, gridOneHot v)) →
      (∀ u v, LinearIndependent F (Sum.elim (X u) (Y v))) →
      GridIndependent (d + 2) (Function.uncurry X) (Function.uncurry Y)

/-- A large signed mean on two spread sets yields a grid with a large signed mean. -/
@[expose] def GridSample : Prop :=
  ∀ n d i j m r s p q L e : ℕ, i + j = d → 1 ≤ m → 1 ≤ r → 1 ≤ s →
    r ≤ p → r + s ≤ q → (m ^ i + 1) * 2 ^ (2 * d * m + 2 * e + 12) ≤ 2 ^ L →
    ∀ (A B : Finset (V n)) (T : V n → V n → ℝ),
      GridSpread p L A → GridSpread q L B → (∀ x ∈ A, ∀ y ∈ B, |T x y| ≤ 1) →
      4 / (2 : ℝ) ^ e < gridMean A (fun x => gridMean B (T x)) →
      ∃ (X : Fin (r * m ^ i) → V n) (Y : Fin (s * m ^ j) → V n),
        (∀ k, X k ∈ A) ∧ (∀ l, Y l ∈ B) ∧ GridIndependent (d + 2) X Y ∧
        1 / (2 : ℝ) ^ e < gridMean Finset.univ
          (fun t : Fin (r * m ^ i) × Fin (s * m ^ j) => T (X t.1) (Y t.2))

end PolynomialSums
