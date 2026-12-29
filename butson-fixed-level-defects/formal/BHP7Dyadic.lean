module

public import BHP7PhysicalRankBridge

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

public section

/-! Sylvester witnesses on ordered labels, including the empty word
at height zero. Only the six-by-six input is still conditional. -/

noncomputable section
namespace Butson.EightGap

/-- Walsh matrix of order two with negative entry at the pair of true bits. -/
def walsh : Matrix Bool Bool ℝ := Matrix.of fun a b => if a && b then -1 else 1

theorem two_real : RealHadamard walsh := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [walsh]
  · intro i k
    cases i <;> cases k <;> norm_num [walsh, Fintype.sum_bool, Fintype.card_bool]

/-- Binary words indexing a tensor power of the two-by-two sign matrix. -/
abbrev BitsAt (r : ℕ) := Fin r → Bool

/-- Walsh matrix on binary words, expressed as a product over positions. -/
def words (r : ℕ) : Matrix (BitsAt r) (BitsAt r) ℝ :=
  Matrix.of fun i j => ∏ t, walsh (i t) (j t)

theorem words_ok (r : ℕ) : RealHadamard (words r) := by
  constructor
  · intro i j
    have one : words r i j * words r i j = 1 := by
      change (∏ t, walsh (i t) (j t)) * (∏ t, walsh (i t) (j t)) = 1
      rw [← Finset.prod_mul_distrib]
      simp [two_real.square]
    have z : (words r i j - 1) * (words r i j + 1) = 0 := by
      calc
        _ = words r i j * words r i j - 1 := by ring
        _ = 0 := sub_eq_zero.mpr one
    rcases mul_eq_zero.mp z with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · right
      calc
        _ = words r i j + 1 - 1 := by ring
        _ = -1 := by rw [e, zero_sub]
  · intro i k
    calc
      _ = ∏ t : Fin r, ∑ b : Bool, walsh (i t) b * walsh (k t) b := by
        rw [Fintype.prod_sum (κ := fun _ : Fin r => Bool)
          (fun t b => walsh (i t) b * walsh (k t) b)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [words, Matrix.of_apply, Finset.prod_mul_distrib]
      _ = _ := by
        simp only [two_real.rows, Fintype.prod_ite_zero, Finset.prod_const,
          BitsAt, Fintype.card_fun, Finset.card_univ, Nat.cast_pow, funext_iff]
        by_cases same : ∀ a, i a = k a
        · simp only [ite_eq_left same]
        · simp only [ite_eq_right same]

/-- Identify the indices below `2^r` with binary words of length `r`. -/
def addresses (r : ℕ) : Fin (2^r) ≃ BitsAt r :=
  (Fintype.equivFinOfCardEq (α := BitsAt r)
    (by simp only [BitsAt, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] :
      Fintype.card (BitsAt r) = 2^r)).symm

/-- Real Hadamard factor of dyadic order on consecutive finite indices. -/
def dyadic (r : ℕ) : Matrix (Fin (2^r)) (Fin (2^r)) ℝ :=
  Matrix.of fun i j => words r (addresses r i) (addresses r j)

theorem dyadic_ok (r : ℕ) : RealHadamard (dyadic r) := by
  refine ⟨fun i j => (words_ok r).sign (addresses r i) (addresses r j), ?_⟩
  intro i k
  let e := addresses r
  calc
    _ = ∑ b, words r (e i) b * words r (e k) b := by
      refine Fintype.sum_equiv e _ _ ?_
      intro x
      rfl
    _ = _ := by
      rw [(words_ok r).rows, ← Fintype.card_congr e]
      simp only [e.injective.eq_iff]

theorem dyadic_readout {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℂ} (h6 : Fintype.card I = 6) (s : Core H) (p : Sectors H)
    (r : ℕ) : RealHadamard (dyadic r) ∧ Readout (dyadic r) H := by
  let : Nonempty (Fin (2^r)) := ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) r⟩⟩
  exact ⟨dyadic_ok r, ordered_readout (dyadic_ok r) h6 s p⟩

end Butson.EightGap
end
