module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   The import of WGWeights is omitted. See PROVENANCE.md. -/

public import WalshRank

import WMultiCompress

/-! # Replacing both label fibers by bounded weights -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

private theorem weighted_rep {U V : Type} [Fintype U] [Fintype V] [Nonempty U]
    [DecidableEq V] (μ : U → ℝ) (a : U → V) (d : ℝ) (u : U → ℝ) (F : U → V → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hd : 0 < d) (hu : ∀ x, |u x| ≤ 1)
    (hm : ∀ z, (∑ x, if a x = z then μ x else 0) ≤ d) :
    ∃ (s : V → U) (c : V → ℝ), (∀ z, |c z| ≤ 1) ∧
      (∑ x, μ x * (u x * F x (a x))) = d * ∑ z, c z * F (s z) z := by
  obtain ⟨s, w, hw, he⟩ :=
    condense μ a d (fun x z => u x * F x z) hμ hd (by convert hm)
  refine ⟨s, fun z => w z * u (s z), ?_, ?_⟩
  · intro z
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hw z) (abs_nonneg _)).trans (by simpa using hu (s z))
  · simpa only [mul_assoc] using he

/-- The representatives are chosen successively and need not belong to their fibers.
On each side a signed ratio rescales the original weight at the chosen representative. -/
theorem fold_labels {n : ℕ} {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (μ : U → ℝ) (ν : V → ℝ) (a : U → Word n) (b : V → Word n)
    (D E : ℝ) (F : U → V → ℝ) (u : U → ℝ) (v : V → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hd : 0 < D) (he : 0 < E)
    (ha : ∀ z, (∑ x, if a x = z then μ x else 0) ≤ D / 2 ^ n)
    (hb : ∀ w, (∑ y, if b y = w then ν y else 0) ≤ E / 2 ^ n)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    ∃ (s : Word n → U) (t : Word n → V) (c d : Word n → ℝ),
      (∀ z, |c z| ≤ 1) ∧ (∀ w, |d w| ≤ 1) ∧
      (∑ x, ∑ y, μ x * ν y * (u x * v y * F x y * walsh (a x) (b y))) =
      D * E * corr (fun z w => c z * d w * F (s z) (t w)) := by
  let G := fun x z => ∑ y, ν y * (v y * F x y * walsh z (b y))
  obtain ⟨s, c, hc, h₁⟩ := weighted_rep μ a (D / 2 ^ n) u G hμ (by positivity) hu ha
  let H := fun y w => ∑ z, c z * F (s z) y * walsh z w
  obtain ⟨t, d, ht, h₂⟩ := weighted_rep ν b (E / 2 ^ n) v H hν (by positivity) hv hb
  refine ⟨s, t, c, d, hc, ht, ?_⟩
  calc
    _ = ∑ x, μ x * (u x * G x (a x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = D / 2 ^ n * ∑ y, ν y * (v y * H y (b y)) := by
      rw [h₁]
      congr 1
      simp only [G, H, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
      rw [h₂, corr, two_mul, pow_add]
      have h₃ : (∑ w, d w * H (t w) w) =
          ∑ z, ∑ w, walsh z w * (c z * d w * F (s z) (t w)) := by
        simp only [H, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
      rw [h₃]
      ring

end WalshRank.Product
