module

public import WGeoLayout

import OAITensorPriceBasic
import WGeoEnds
import WGeoRouting

/-! # The total price of a fixed pattern of crossings -/

public section
noncomputable section

open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge.Grid

variable {A : Type} [AddCommGroup A] [Fintype A] {m r : ℕ} [NeZero r]

omit [NeZero r] in
private theorem price_sum (e : Cell r → Bool) (u g C : ℝ) (m : ℕ) :
    (∑ c, (u - g + (if e c then C else 0)) * m) =
    (r:ℝ)^2 * (u-g) * m + C*m*bad e := by
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cell,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, bad]
  ring

/-- With r rows and blocks of length m the saving is proportional to rm.
Each use of the residual in place of the approximation adds at most Cm/r. -/
theorem price_pattern (p q d P Q D : Plane) (hd : p+q=d)
    (g C : ℝ) (hn : 0 < bits A)
    (hr : endsCost p q P Q r + 4 * ropeCost p q d D r ≤
        r * (bulk P Q D - wt p q d + g / (4 * bits A)))
    (hs : 4 * dist P Q * bits A ≤ g * r)
    (b : Walsh (Fin m → A)) (f : Bool → PhaseMat (Fin m → A))
    (lo : ∀ σ, TP (tile p q d (Fin m → A)) (crossed b (f false) σ)
          ((wt p q d * bits A - g) * m))
    (hi : ∀ σ, TP (tile p q d (Fin m → A)) (crossed b (f true) σ)
          ((wt p q d * bits A - g + C) * m))
    (σ : Path (Fin m → A) r) (e : Cell r → Bool) :
    TP (frame P Q D (Fin m → A) r) (run b (branch b f σ e))
      ((bulk P Q D * bits A - g/2) * r * m + C * m / r * bad e) := by
  let cost (c : Cell r) := (wt p q d * bits A - g + (if e c then C else 0)) * m
  have ht (c : Cell r) : TP (tile p q d (Fin m → A))
      (tmul (branch b f σ e c) (wire (Gate (Fin m → A)) ℂ)) (cost c) := by
    unfold cost branch
    cases e c
    · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero, crossed] using lo (σ c)
    · exact hi (σ c)
  have hp := routed p q d D hd _ _ ht
  refine (tp_ends b _ p q P Q D _ hp).mono ?_
  dsimp only [cost]
  rw [price_sum, bits_fun, Nat.card_fin]
  have hrpos : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hu : (endsCost p q P Q r + 4 * ropeCost p q d D r) * bits A ≤
      (r:ℝ) * ((bulk P Q D - wt p q d) * bits A + g / 4) := by
    refine (mul_le_mul_of_nonneg_right hr hn.le).trans_eq ?_
    field_simp
  have hx : (r:ℝ)⁻¹ * ((r:ℝ)^2 * (wt p q d * bits A-g) * m + C*m*bad e) =
      r * (wt p q d * bits A - g) * m + C * m / r * bad e := by
    field_simp
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) m)]

end WalshRank.Bridge.Grid
