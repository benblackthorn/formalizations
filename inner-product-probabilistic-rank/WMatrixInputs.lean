module

public import WalshRank

import WGeoCompare
import WMatrixExamples
import WRGap
import WSign
import WSolution

/-! # Concrete applications of the Walsh matrix estimates -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

private def ones : CM 16 := Matrix.of fun _ _ => 1

private theorem ones_rank_le_rpow {D : ℝ} (hD : 0 ≤ D) :
    (ones.rank : ℝ) ≤ (2 : ℝ) ^ D := by
  rw [show ones.rank = 1 from ones_rank 16, Nat.cast_one]
  exact Real.one_le_rpow (by norm_num) hD

private theorem entries_eq_zero {n : ℕ} {P : Word n → Word n → Prop}
    (h : ∀ x y, ¬ P x y) : entries P = 0 := by
  let : IsEmpty {z : Word n × Word n // P z.1 z.2} :=
    ⟨fun z => h z.1.1 z.1.2 z.2⟩
  exact Nat.card_of_isEmpty

private theorem ones_changes : changes ones ones = 0 :=
  entries_eq_zero fun _ _ h => h rfl

private theorem single_changes : changes (Matrix.single (0 : Word 16) 0 1) 0 = 1 := by
  let E : Type := {z : Word 16 × Word 16 // Matrix.single 0 0 1 z.1 z.2 ≠ (0 : ℂ)}
  change Nat.card E = 1
  let : Nonempty E := ⟨⟨(0, 0), by simp⟩⟩
  have origin (z : E) : z.val = (0, 0) := by
    by_contra h
    exact z.property (Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hx, hy⟩ =>
      h (Prod.ext hx.symm hy.symm))
  let : Subsingleton E := ⟨fun a b => Subtype.ext ((origin a).trans (origin b).symm)⟩
  exact Nat.card_unique

/-- The unchanged all-ones matrix gives the comparison bound at `(p, q) = (1/2, 0)`. -/
theorem comparison_applied :
    cosSq (Matrix.of (fun _ _ => 1) : CM 16) ≤ (2 : ℝ) ^ (1 - 8 / (4 * Real.sqrt 2)) := by
  have h := WalshRank.Verified.comparison 16 (1 / 2) 0 ones ones (by decide) (by norm_num)
    le_rfl (by norm_num) (ones_nonzero 16)
    (by
      rw [ones_changes, Nat.cast_zero]
      positivity)
    (ones_rank_le_rpow (by norm_num))
  norm_num at h ⊢
  exact h

/-- A single edit to the zero matrix gives the comparison bound at `(p, q) = (0, 1/2)`. -/
theorem comparison_edits_applied :
    let X : CM 16 := Matrix.single 0 0 1
    cosSq X ≤ (2 : ℝ) ^ (1 - 8 / (4 * Real.sqrt 2)) := by
  intro X
  have h := Bridge.comparison 16 0 (1 / 2) X 0 (by decide) le_rfl (by norm_num)
    (by norm_num)
    (by
      intro hzero
      simpa [X] using congrArg (fun M : CM 16 => M 0 0) hzero)
    (by
      rw [show changes X 0 = 1 from single_changes, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity))
    (by simp)
  norm_num at h ⊢
  exact h

/-- The unchanged all-ones matrix at `n = A = 16` has squared overlap below `2^(-1/2)`. -/
theorem overlap_applied :
    cosSq (Matrix.of (fun _ _ => 1) : CM 16) < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = 1 - 3 * 16 / 32 by norm_num]
  exact WalshRank.Verified.overlap 16 16 ones ones (by norm_num) (by norm_num) (ones_nonzero 16)
    (by simp [ones_changes, Sparse])
    (ones_rank_le_rpow (Real.sqrt_nonneg _))

/-- At `n = A = 16`, half the Walsh matrix has rank strictly above the cutoff.
Every entry has error exactly one half, so the exception count is zero. -/
theorem rigidity_applied :
    let B : CM 16 := (1 / 2 : ℂ) • walshMatrix 16
    (2 : ℝ) ^ cutoff 16 16 < (B.rank : ℝ) := by
  intro B
  refine WalshRank.Verified.rigidity 16 16 B le_rfl (by norm_num) ?_
  have hdist (x y : Word 16) : ‖B x y - (walsh x y : ℂ)‖ = 1 / 2 := by
    let s : ℂ := walsh x y
    change ‖(1 / 2 : ℂ) * s - s‖ = 1 / 2
    rw [show (1 / 2 : ℂ) * s - s = -(1 / 2 * s) by ring, norm_neg, norm_mul, Complex.norm_div]
    rcases walsh_sign x y with h | h <;> simp [s, h]
  rw [entries_eq_zero (fun x y => by rw [hdist]; exact lt_irrefl _)]
  simp [Sparse]

/-- The sparse term alone can account for a nonzero matrix at the upper endpoint A = n. -/
theorem single_overlap_applied :
    let X : CM 16 := Matrix.single 0 0 1
    cosSq X < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
  intro X
  have hx : X ≠ 0 := by
    intro h
    simpa [X] using congrArg (fun M : CM 16 => M 0 0) h
  have hs : Sparse (changes X 0) 16 16 := by
    rw [show changes X 0 = 1 from single_changes]
    norm_num [Sparse, Real.rpow_ofNat]
  rw [show (-1 / 2 : ℝ) = 1 - 3 * 16 / 32 by norm_num]
  exact Bridge.overlap 16 16 X 0 (by norm_num) (by norm_num) hx hs (by simp; positivity)

end WalshRank.Examples
