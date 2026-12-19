module

public import WalshRank

/-! # Sign table normalization and Walsh overlap

Basic finite-sum identities for lifted `±1` tables: cardinality of `Word n`,
nonvanishing of `liftTable f`, energy normalization, equality between `cosSq`
and squared correlation, and the unit bound on `|corr f|`.
-/

public section
open Classical
namespace WalshRank

/-- There are `2 ^ n` binary input words of length `n`. -/
theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The Walsh matrix is a sign table in every dimension. -/
theorem walsh_sign {n : ℕ} : IsSign (walsh (n := n)) := by
  intro x y
  unfold walsh
  split <;> simp

private theorem abs_of_isSign {n : ℕ} {f : Table n} (hf : IsSign f) (x y : Word n) :
    |f x y| = 1 := by
  rcases hf x y with h | h <;> simp only [h, abs_one, abs_neg]

/-- Every Walsh sign has absolute value one. -/
theorem abs_walsh {n : ℕ} (x y : Word n) : |walsh x y| = 1 :=
  abs_of_isSign walsh_sign x y

/-- Summing `1` over all pairs of binary words of length `n` gives `2 ^ (2 * n)`. -/
theorem sum_one_words (n : ℕ) :
    (∑ _x : Word n, ∑ _y : Word n, (1 : ℝ)) = (2 : ℝ) ^ (2 * n) := by
  simp only [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, ← two_mul]

/-- A lifted sign table has total squared entry norm `2 ^ (2 * n)`. -/
theorem energy_liftTable {n : ℕ} {f : Table n} (hf : IsSign f) :
    energy (liftTable f) = (2 : ℝ) ^ (2 * n) := by
  unfold energy liftTable
  have hterm : ∀ x y : Word n, ‖(f x y : ℂ)‖ ^ 2 = (1 : ℝ) := by
    intro x y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_isSign hf x y, one_pow]
  simp only [Matrix.of_apply, hterm]
  exact sum_one_words n

private theorem liftTable_ne_zero {n : ℕ} {f : Table n} (hf : IsSign f) :
    liftTable f ≠ 0 := by
  intro h0
  have hval : (f 0 0 : ℂ) = 0 := by
    have h := congrArg (fun M : CM n => M 0 0) h0
    simpa only [liftTable, Matrix.of_apply, Matrix.zero_apply] using h
  have hreal : f 0 0 = 0 := Complex.ofReal_eq_zero.mp hval
  have habs : |f 0 0| = 1 := abs_of_isSign hf 0 0
  rw [hreal, abs_zero] at habs
  exact zero_ne_one habs

private theorem cosSq_liftTable {n : ℕ} {f : Table n} (hf : IsSign f) :
    cosSq (liftTable f) = corr f ^ 2 := by
  unfold cosSq corr
  rw [energy_liftTable hf]
  have hsum :
      (∑ x : Word n, ∑ y : Word n, (walsh x y : ℂ) * liftTable f x y) =
        ((∑ x : Word n, ∑ y : Word n, walsh x y * f x y : ℝ) : ℂ) := by
    simp only [liftTable, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sq, ← div_pow]

private theorem abs_corr_le_one {n : ℕ} {f : Table n} (hf : IsSign f) :
    |corr f| ≤ 1 := by
  unfold corr
  have hden : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := pow_pos two_pos (2 * n)
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  calc
    |∑ x : Word n, ∑ y : Word n, walsh x y * f x y|
        ≤ ∑ x : Word n, |∑ y : Word n, walsh x y * f x y| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Word n, ∑ y : Word n, |walsh x y * f x y| := by
          refine Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x : Word n, ∑ _y : Word n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_walsh, abs_of_isSign hf x y, mul_one]
    _ = (2 : ℝ) ^ (2 * n) := sum_one_words n

/-- Every sign table lifts to a nonzero matrix whose squared Walsh cosine equals its squared
uniform correlation, and whose correlation has magnitude at most `1`. -/
theorem sign_overlap : SignOverlap := by
  intro n f hf
  exact ⟨liftTable_ne_zero hf, cosSq_liftTable hf, abs_corr_le_one hf⟩

end WalshRank
