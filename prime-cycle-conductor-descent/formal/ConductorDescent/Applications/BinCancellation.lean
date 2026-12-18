module

public import ConductorDescent.Statements.Pairs
import ConductorDescent.Applications.WeightedSums
import ConductorDescent.Applications.VanishingLists
import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing restricted to one powered ratio

All roots have order dividing a power of five. For each multiple L of five,
restricting a vanishing completed row or corrected lag to terms with a
fixed Lth power preserves vanishing. Only the marked terms at one
require a correction.
-/

public section

namespace ConductorDescent

variable {a L : ℕ} {G : Type*} [Fintype G] {A B : G → ℂ}

private theorem vanish_at_label {ι : Type*} [Fintype ι] {W : ι → ℂ}
    (hw : IsRow (5 ^ a) W) (hs : ∑ i, W i = 0)
    (hl : 5 ∣ L) (z : ℂ) : (∑ i, if W i ^ L = z then W i else 0) = 0 := by
  by_cases hz : L = 0
  · simp only [hz, pow_zero]
    split <;> simp [hs]
  have hc (p : ℕ) (hp : p.Prime) (hd : p ∣ 5 ^ a) (_ : p ≤ Fintype.card ι) : p ∣ L :=
    (hp.dvd_of_dvd_pow hd).trans hl
  have he := weighted_short_sum (pow_pos (by decide) a) (Nat.pos_of_ne_zero hz) hc hw hs le_rfl
    (fun u => if u = z then 1 else 0)
  simpa only [ite_mul, one_mul, zero_mul] using he

theorem sum_at_label (hw : IsRow (5 ^ a) A) (hs : rowSum A = -1)
    (hl : 5 ∣ L) (z : ℂ) :
    (∑ x, if A x ^ L = z then A x else 0) = if z = 1 then -1 else 0 := by
  have h := vanish_at_label (completed_alphabet hw) (completed_sum hs) hl z
  rw [Fintype.sum_option] at h
  simp only [completedRow, Option.elim_none, Option.elim_some, one_pow] at h
  by_cases he : z = 1
  · rw [he, ite_eq_left rfl] at h
    rw [he, ite_eq_left rfl]
    exact eq_neg_of_add_eq_zero_right h
  rw [ite_eq_right (Ne.symm he), zero_add] at h
  rwa [ite_eq_right he]

variable [Group G]

/-- The contribution of one physical row at a prescribed label and lag. -/
@[expose]
noncomputable def binLag (A : G → ℂ) (L : ℕ) (z : ℂ) (t : G) : ℂ :=
  ∑ x, if (A x * star (A (x * t))) ^ L = z then A x * star (A (x * t)) else 0

private theorem one_lag (hw : IsRow (5 ^ a) A) {z : ℂ} (hz : z ≠ 1) :
    binLag A L z 1 = 0 := by
  have hu (x) := Complex.norm_eq_one_of_pow_eq_one (hw x) (pow_ne_zero _ (by decide))
  simp only [binLag, mul_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one, ite_eq_right hz.symm,
    Finset.sum_const_zero]

theorem bin_lag_vanish (hp : (A, B) ∈ legendrePairs (5 ^ a) G) (hl : 5 ∣ L)
    {z : ℂ} (hz : z ≠ 1) (t : G) : binLag A L z t + binLag B L z t = 0 := by
  by_cases ht : t = 1
  · rw [ht, one_lag hp.1 hz, one_lag hp.2.1 hz, add_zero]
  have h := vanish_at_label (corrected_alphabet hp t) (corrected_sum hp ht) hl z
  simp only [Fintype.sum_sum_type, Fintype.sum_option, correctedList, Sum.elim_inl,
    Sum.elim_inr, completedRow, Option.elim_none, Option.elim_some, one_pow,
    ite_eq_right hz.symm, zero_add] at h
  exact h

end ConductorDescent
