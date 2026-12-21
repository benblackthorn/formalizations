module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the omitted declarations and changes to headings. -/

public import WalshRank

import WVote

/-! # Weighted sign correlation -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

private theorem prank_sign_weights {n r : ℕ} {ε : ℝ} {f : Table n}
    (s t : Word n → ℝ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) (ht : ∀ y, t y = 1 ∨ t y = -1)
    (hf : IsSign f) (hpr : PRank f r ε) :
    IsSign (fun x y => s x * t y * f x y) ∧ PRank (fun x y => s x * t y * f x y) r ε := by
  refine ⟨fun x y => ?_, ?_⟩
  · rcases hs x with hx | hx <;> rcases ht y with hy | hy <;> rcases hf x y with hxy | hxy <;>
      simp [hx, hy, hxy]
  · obtain ⟨Ω, hfin, p, M, hp0, hpsum, hrank, herr⟩ := hpr
    let S : CM n := Matrix.vecMulVec (fun x => (s x : ℂ)) (fun y => (t y : ℂ))
    refine ⟨Ω, hfin, p, fun ω => S.hadamard (M ω), hp0, hpsum, ?_, ?_⟩
    · intro ω
      calc
        (S.hadamard (M ω)).rank ≤ S.rank * (M ω).rank := WalshRank.rank_hadamard_le _ _
        _ ≤ 1 * r := Nat.mul_le_mul (Matrix.rank_vecMulVec_le _ _) (hrank ω)
        _ = r := Nat.one_mul r
    · intro x y
      refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (herr x y)
      by_cases h2 : M ω x y = (f x y : ℂ)
      · have h1 : S.hadamard (M ω) x y = ((s x * t y * f x y : ℝ) : ℂ) := by
          simp only [S, Matrix.hadamard_apply, Matrix.vecMulVec_apply, h2]
          push_cast
          ring
        dsimp only
        rw [ite_eq_left h1, ite_eq_left h2]
      · dsimp only
        rw [ite_eq_right h2]
        split_ifs
        · exact hp0 ω
        · exact le_rfl

private theorem abs_sum_mul_le_max_sign {ι : Type*} [Fintype ι] (w v : ι → ℝ)
    (hw : ∀ i, |w i| ≤ 1) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |∑ i, w i * v i| ≤ ∑ i, s i * v i := by
  refine ⟨fun i => if 0 ≤ v i then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
  calc
    |∑ i, w i * v i| ≤ ∑ i, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (if 0 ≤ v i then (1 : ℝ) else -1) * v i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      have h1 : |w i| * |v i| ≤ 1 * |v i| :=
        mul_le_mul_of_nonneg_right (hw i) (abs_nonneg (v i))
      rw [one_mul] at h1
      have h2 : |v i| = (if 0 ≤ v i then (1 : ℝ) else -1) * v i := by
        split_ifs with hv
        · rw [one_mul, abs_of_nonneg hv]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hv)]
      rw [← h2]
      exact h1

private theorem corr_weights_le {n : ℕ} {B : ℝ} (T : Table n)
    (hsign : ∀ s t : Word n → ℝ,
      (∀ x, s x = 1 ∨ s x = -1) → (∀ y, t y = 1 ∨ t y = -1) →
      |corr (fun x y => s x * t y * T x y)| ≤ B)
    (a b : Word n → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ y, |b y| ≤ 1) :
    |corr (fun x y => a x * b y * T x y)| ≤ B := by
  let R : Word n → ℝ := fun x => ∑ y, b y * (walsh x y * T x y)
  obtain ⟨s, hs, hrow⟩ := abs_sum_mul_le_max_sign a R ha
  let C : Word n → ℝ := fun y => ∑ x, s x * (walsh x y * T x y)
  obtain ⟨t, ht, hcol⟩ := abs_sum_mul_le_max_sign b C hb
  have h1 : (∑ x, ∑ y, walsh x y * (a x * b y * T x y)) = ∑ x, a x * R x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have h2 : (∑ x, s x * R x) = ∑ y, b y * C y := by
    calc
      (∑ x, s x * R x) = ∑ x, ∑ y, s x * (b y * (walsh x y * T x y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ y, ∑ x, s x * (b y * (walsh x y * T x y)) := Finset.sum_comm
      _ = ∑ y, b y * C y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
  have h3 : (∑ y, t y * C y) = ∑ x, ∑ y, walsh x y * (s x * t y * T x y) := by
    calc
      (∑ y, t y * C y) = ∑ y, ∑ x, t y * (s x * (walsh x y * T x y)) := by
        refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
      _ = ∑ x, ∑ y, t y * (s x * (walsh x y * T x y)) := Finset.sum_comm
      _ = ∑ x, ∑ y, walsh x y * (s x * t y * T x y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hsum : |∑ x, ∑ y, walsh x y * (a x * b y * T x y)| ≤
      |∑ x, ∑ y, walsh x y * (s x * t y * T x y)| := by
    calc
      |∑ x, ∑ y, walsh x y * (a x * b y * T x y)|
          = |∑ x, a x * R x| := by rw [h1]
      _ ≤ ∑ x, s x * R x := hrow
      _ = ∑ y, b y * C y := h2
      _ ≤ |∑ y, b y * C y| := le_abs_self _
      _ ≤ ∑ y, t y * C y := hcol
      _ = ∑ x, ∑ y, walsh x y * (s x * t y * T x y) := h3
      _ ≤ |∑ x, ∑ y, walsh x y * (s x * t y * T x y)| := le_abs_self _
  have hden : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := pow_pos two_pos _
  have hcorr : |corr (fun x y => a x * b y * T x y)| ≤
      |corr (fun x y => s x * t y * T x y)| := by
    simp only [corr, abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right hsum hden.le
  exact le_trans hcorr (hsign s t hs ht)

/-- Row and column signs suffice for bounded separate real weights at any fixed error. -/
theorem weighted_bound {n r : ℕ} {ε B : ℝ}
    (hB : ∀ g : Table n, IsSign g → PRank g r ε → |corr g| ≤ B)
    {g : Table n} (hg : IsSign g) (hpr : PRank g r ε)
    (a b : Word n → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ y, |b y| ≤ 1) :
    |corr (fun x y => a x * b y * g x y)| ≤ B := by
  refine corr_weights_le g (fun s t hs ht => ?_) a b ha hb
  obtain ⟨hgs, hgp⟩ := prank_sign_weights s t hs ht hg hpr
  exact hB _ hgs hgp

end WalshRank.Gates
