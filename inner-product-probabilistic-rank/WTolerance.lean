module

public import WalshRank
import WSign
import WRGap

/-! # Tolerant rigidity from normalized Walsh overlap

This module proves that the sparse perturbation inequality for normalized Walsh overlap
implies tolerant matrix rigidity on the complement of the exceptional entries.
-/

public section
noncomputable section
open Classical
namespace WalshRank

private lemma walsh_sq {n : ℕ} (x y : Word n) : walsh x y ^ 2 = 1 := by
  simp only [walsh]
  split_ifs <;> norm_num

private lemma norm_walsh {n : ℕ} (x y : Word n) : ‖(walsh x y : ℂ)‖ = 1 := by
  simp only [walsh]
  split_ifs <;> simp

private lemma entries_mono {n : ℕ} {P Q : Word n → Word n → Prop}
    (hPQ : ∀ x y, P x y → Q x y) : entries P ≤ entries Q := by
  unfold entries
  refine Nat.card_le_card_of_injective (fun z => ⟨z.1, hPQ z.1.1 z.1.2 z.2⟩) ?_
  intro a b hab
  exact Subtype.ext (Subtype.mk.inj hab)

private lemma entry_norm_sq_sub_walsh {n : ℕ} (x y : Word n) (z : ℂ) :
    ‖z - (walsh x y : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * ((walsh x y : ℂ) * z).re + 1 := by
  have hsq : walsh x y ^ 2 = 1 := walsh_sq x y
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    Complex.mul_re, zero_mul, sub_zero]
  nlinarith

private lemma two_mul_re_ge {n : ℕ} (X : CM n)
    (hdist : ∀ x y, ‖X x y - (walsh x y : ℂ)‖ ≤ 1 / 2) :
    energy X + (3 / 4 : ℝ) * (2 : ℝ) ^ (2 * n) ≤
      2 * (∑ x, ∑ y, (walsh x y : ℂ) * X x y).re := by
  have hpoint : ∀ x y,
      ‖X x y‖ ^ 2 + (3 / 4 : ℝ) ≤ 2 * ((walsh x y : ℂ) * X x y).re := by
    intro x y
    have hnorm : ‖X x y - (walsh x y : ℂ)‖ ^ 2 ≤ (1 / 4 : ℝ) := by
      have h0 : 0 ≤ ‖X x y - (walsh x y : ℂ)‖ := norm_nonneg _
      have h1 : ‖X x y - (walsh x y : ℂ)‖ ≤ 1 / 2 := hdist x y
      nlinarith
    have heq := entry_norm_sq_sub_walsh x y (X x y)
    linarith
  have hsum :
      (∑ x : Word n, ∑ y : Word n, (‖X x y‖ ^ 2 + (3 / 4 : ℝ))) ≤
        ∑ x : Word n, ∑ y : Word n, 2 * ((walsh x y : ℂ) * X x y).re :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpoint x y
  have hlhs :
      (∑ x : Word n, ∑ y : Word n, (‖X x y‖ ^ 2 + (3 / 4 : ℝ))) =
        energy X + (3 / 4 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    simp only [Finset.sum_add_distrib, energy]
    have hconst :
        (∑ _x : Word n, ∑ _y : Word n, (3 / 4 : ℝ)) = (3 / 4 : ℝ) * (2 : ℝ) ^ (2 * n) := by
      calc
        (∑ _x : Word n, ∑ _y : Word n, (3 / 4 : ℝ))
            = ∑ _x : Word n, ∑ _y : Word n, (3 / 4 : ℝ) * (1 : ℝ) := by simp
        _ = (3 / 4 : ℝ) * (∑ _x : Word n, ∑ _y : Word n, (1 : ℝ)) := by
            simp only [← Finset.mul_sum]
        _ = (3 / 4 : ℝ) * (2 : ℝ) ^ (2 * n) := by rw [sum_one_words n]
    rw [hconst]
  have hrhs :
      (∑ x : Word n, ∑ y : Word n, 2 * ((walsh x y : ℂ) * X x y).re) =
        2 * (∑ x, ∑ y, (walsh x y : ℂ) * X x y).re := by
    simp only [← Finset.mul_sum, Complex.re_sum]
  linarith

private lemma ne_zero_and_energy_pos {n : ℕ} (X : CM n)
    (hdist : ∀ x y, ‖X x y - (walsh x y : ℂ)‖ ≤ 1 / 2) :
    X ≠ 0 ∧ 0 < energy X := by
  have h00 : (1 / 2 : ℝ) ≤ ‖X 0 0‖ := by
    have htri : ‖(walsh (0 : Word n) 0 : ℂ)‖ - ‖X 0 0‖ ≤ ‖(walsh (0 : Word n) 0 : ℂ) - X 0 0‖ :=
      norm_sub_norm_le _ _
    rw [norm_walsh, norm_sub_rev] at htri
    linarith [hdist 0 0]
  refine ⟨?_, ?_⟩
  · intro hzero
    have : ‖X 0 0‖ = 0 := by simp [hzero]
    linarith
  · have hpos : 0 < ‖X 0 0‖ ^ 2 := by nlinarith
    have hle1 : ‖X 0 0‖ ^ 2 ≤ ∑ y : Word n, ‖X 0 y‖ ^ 2 :=
      Finset.single_le_sum (fun y _ => sq_nonneg ‖X 0 y‖) (Finset.mem_univ 0)
    have hle2 : (∑ y : Word n, ‖X 0 y‖ ^ 2) ≤ ∑ x : Word n, ∑ y : Word n, ‖X x y‖ ^ 2 :=
      Finset.single_le_sum
        (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg ‖X x y‖)
        (Finset.mem_univ 0)
    exact lt_of_lt_of_le hpos (le_trans hle1 hle2)

private lemma cosSq_ge_three_fourths {n : ℕ} (X : CM n)
    (hdist : ∀ x y, ‖X x y - (walsh x y : ℂ)‖ ≤ 1 / 2) :
    (3 / 4 : ℝ) ≤ cosSq X := by
  set N2 : ℝ := (2 : ℝ) ^ (2 * n)
  set s : ℝ := energy X
  set S : ℂ := ∑ x, ∑ y, (walsh x y : ℂ) * X x y
  set t : ℝ := S.re
  have hN2 : 0 < N2 := by positivity
  have hs : 0 < s := (ne_zero_and_energy_pos X hdist).2
  have h2t : s + (3 / 4 : ℝ) * N2 ≤ 2 * t := two_mul_re_ge X hdist
  have ht2 : (3 / 4 : ℝ) * (N2 * s) ≤ t ^ 2 := by
    have hsum_pos : 0 ≤ s + (3 / 4 : ℝ) * N2 := by positivity
    have hsq1 : (s + (3 / 4 : ℝ) * N2) ^ 2 ≤ (2 * t) ^ 2 := by nlinarith
    have hsq2 : 0 ≤ (s - (3 / 4 : ℝ) * N2) ^ 2 := sq_nonneg _
    nlinarith
  have hre : t ^ 2 ≤ ‖S‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg S.im]
  have hnum : (3 / 4 : ℝ) * (N2 * s) ≤ ‖S‖ ^ 2 := le_trans ht2 hre
  exact (le_div_iff₀ (mul_pos hN2 hs)).2 hnum

private lemma rpow_le_three_fourths {A : ℝ} (hA : 16 ≤ A) :
    (2 : ℝ) ^ (1 - 3 * A / 32) ≤ 3 / 4 := by
  have h1 : (2 : ℝ) ^ (1 - 3 * A / 32) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by nlinarith
  exact le_trans h1 h2

/-- Tolerant rigidity on the complement of the exceptional entries follows from the
sparse perturbation inequality for normalized Walsh overlap. -/
theorem Bridge.rigidity : Rigidity := by
  intro n A B hA16 hAn hSp
  by_contra hRank
  have hRankLe : (B.rank : ℝ) ≤ (2 : ℝ) ^ cutoff n A := not_lt.mp hRank
  let X : CM n := Matrix.of fun x y =>
    if 1 / 2 < ‖B x y - (walsh x y : ℂ)‖ then (walsh x y : ℂ) else B x y
  have hdist : ∀ x y, ‖X x y - (walsh x y : ℂ)‖ ≤ 1 / 2 := by
    intro x y
    simp only [X, Matrix.of_apply]
    split_ifs with hgt
    · simp
    · exact not_lt.mp hgt
  have hch : changes X B ≤ entries fun x y => 1 / 2 < ‖B x y - (walsh x y : ℂ)‖ := by
    apply entries_mono
    intro x y hne
    by_contra hle
    exact hne (by simp only [X, Matrix.of_apply, ite_eq_right_iff]; intro hgt; exact absurd hgt hle)
  have hSpX : Sparse (changes X B) A n := by
    unfold Sparse at hSp ⊢
    calc
      (changes X B : ℝ) * (2 : ℝ) ^ A
          ≤ (entries (fun x y => 1 / 2 < ‖B x y - (walsh x y : ℂ)‖) : ℝ) * (2 : ℝ) ^ A :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hch) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * n) := hSp
  have hXne : X ≠ 0 := (ne_zero_and_energy_pos X hdist).1
  have hlt : cosSq X < (2 : ℝ) ^ (1 - 3 * A / 32) :=
    Bridge.overlap n A X B (by linarith) hAn hXne hSpX hRankLe
  have hge : (3 / 4 : ℝ) ≤ cosSq X := cosSq_ge_three_fourths X hdist
  have hle : (2 : ℝ) ^ (1 - 3 * A / 32) ≤ 3 / 4 :=
    rpow_le_three_fourths hA16
  linarith

end WalshRank
