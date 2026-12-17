module

public import PolynomialSums

/-! The weak section test with row degree two and column degree d. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Keep exactly the columns that increase the evaluation rank in this row. -/
@[expose] def weakKept {t u : ℕ} (d : ℕ) (Y : Fin u → V t) : Finset (Fin u) :=
  Finset.univ.filter fun j =>
    values d (Y j) ∉ Submodule.span F ((values d ∘ Y) '' Set.Iio j)

/-- The retained cells pass a strict threshold relative to the entire rectangle. -/
@[expose] def WeakLarge {n a t l u : ℕ} (d b : ℕ) (T : (V a × V t) ≃ₗ[F] V n)
    (X : Fin l → V a) (G : Fin u → V a →ᵃ[F] V t) (α : V l) (σ : V u)
    (f : V n → F) : Prop :=
  ((l * u : ℕ) : ℝ) / 2 ^ b <
    |∑ i, ∑ j ∈ weakKept d (fun j => G j (X i)),
      bitSign (α i + σ j + f (T (X i, G j (X i))))|

/-- One list of sample indices works for all rows. Each index supplies both map and sign. -/
@[expose] def WeakSampling (d : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n a t h l u b : ℕ, 1 ≤ l → 1 ≤ u → 2 ^ (2 * b) ≤ u → C * u ≤ t ^ d →
    ∀ (f : V n → F) (T : (V a × V t) ≃ₗ[F] V n) (X : Fin l → V a)
      (g : V h → V a →ᵃ[F] V t) (σ : V h → F), UniformRows g →
      (∀ i, 1 / (2 : ℝ) ^ b < |sectionScore f T g σ (X i)|) →
      ∃ (s : Fin u → V h) (α : V l), WeakLarge d (b + 1) T X (g ∘ s) α (σ ∘ s) f

/-- Independent quadratic rows allow arbitrary bits on the retained cells. -/
@[expose] def WeakInterpolation (d : ℕ) : Prop :=
  ∀ n a t l u : ℕ, ∀ (T : (V a × V t) ≃ₗ[F] V n) (X : Fin l → V a)
    (Y : Fin l → Fin u → V t), LinearIndependent F (values 2 ∘ X) →
    Function.Surjective (fun (f : Coeff n (d + 2)) (p : Σ i, ↥(weakKept d (Y i))) =>
      eval f (T (X p.1, Y p.1 p.2.val)))

/-- Probability bound for one fixed list of rows, maps and signs. -/
@[expose] def WeakFixedTail (d : ℕ) : Prop :=
  ∀ n a t l u b q : ℕ, (q + 1) * 2 ^ (2 * b + 4) ≤ l * u →
    ∀ (T : (V a × V t) ≃ₗ[F] V n) (X : Fin l → V a) (G : Fin u → V a →ᵃ[F] V t)
      (α : V l) (σ : V u), LinearIndependent F (values 2 ∘ X) →
      Rare (fun f : Coeff n (d + 2) => WeakLarge d b T X G α σ (eval f)) q

/-- Union at rank at most r. Count T only on the row span times the final t coordinates.
Each restricted affine map costs (r + 1) * t bits, including its constant term. -/
@[expose] def WeakRecordTail (d : ℕ) : Prop :=
  ∀ n t r l u b q : ℕ,
    (n * (r + t) + r * l + (r + 1) * t * u + l + u + q + 1) * 2 ^ (2 * b + 4) ≤ l * u →
    Rare (fun f : Coeff n (d + 2) =>
      ∃ (a : ℕ) (T : (V a × V t) ≃ₗ[F] V n) (X : Fin l → V a)
        (G : Fin u → V a →ᵃ[F] V t) (α : V l) (σ : V u),
        spanDim (Set.range X) ≤ r ∧ LinearIndependent F (values 2 ∘ X) ∧
        WeakLarge d b T X G α σ (eval f)) q

end PolynomialSums
