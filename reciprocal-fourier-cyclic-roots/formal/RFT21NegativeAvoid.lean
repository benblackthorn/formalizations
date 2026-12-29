module

public import RFT21FaceStatement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

public section

/- No assumption that the trivial target is nonzero. Only interior
   positive multiples of the actual order may obstruct this check. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

private theorem gap {n s m : ℕ} {r : ℝ}
    (h : 0 < r ∧ ((n : ℝ) - 1) * r ≤ n)
    (sp : 0 < s) (sn : s < n) (mn : m < n) :
    (s : ℝ) * ((n : ℝ) + r) ≠ (n : ℝ) * m := by
  intro e
  have ns : (0 : ℝ) < s := by exact_mod_cast sp
  have nn : (0 : ℝ) < n := by exact_mod_cast (lt_trans sp sn)
  have sm : s < m := by
    by_contra bad
    have d : (m : ℝ) ≤ s := by exact_mod_cast (le_of_not_gt bad)
    nlinarith only [e,mul_pos ns h.1,mul_le_mul_of_nonneg_left d nn.le]
  have u : (s : ℝ) + 1 ≤ m := by exact_mod_cast (show s + 1 ≤ m by omega)
  have v : (s : ℝ) + 1 < n := by exact_mod_cast (show s + 1 < n by omega)
  have t : (s : ℝ) < (n : ℝ) - 1 := by nlinarith only [v]
  nlinarith only [e,mul_le_mul_of_nonneg_left u nn.le,mul_lt_mul_of_pos_right t h.1,h.2]

private theorem reverse_gap {n s m : ℕ} {r : ℝ}
    (h : 0 < r ∧ ((n : ℝ) - 1) * r ≤ n)
    (sp : 0 < s) (sn : s < n) (mp : 0 < m) (mn : m < n) :
    (s : ℝ) * ((n : ℝ) + r) - (n : ℝ) * r ≠ (n : ℝ) * m := by
  intro e
  apply gap (s := n - s) (m := n - m) h (by omega) (by omega) (by omega)
  rw [Nat.cast_sub sn.le,Nat.cast_sub mn.le]
  nlinarith only [e]

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem split_weight (r : ℝ) (χ : AddChar G ℂ) :
    negativePowers G r χ =
    (Fintype.card G : ℂ) + r -
      (if χ = 0 then (Fintype.card G : ℂ) * (r : ℂ) else 0) := by
  classical
  by_cases h : χ = 0
  · simp [negativePowers,h]; ring
  · simp only [negativePowers,ite_eq_right h,sub_zero]

omit [DecidableEq G] in
theorem weight_read (r : ℝ) (S : Finset (AddChar G ℂ)) :
    (∑ χ ∈ S, negativePowers G r χ) =
      (S.card : ℂ) * ((Fintype.card G : ℂ) + r) -
      (if (0 : AddChar G ℂ) ∈ S then (Fintype.card G : ℂ) * (r : ℂ) else 0) := by
  classical
  simp only [split_weight,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  by_cases h : (0 : AddChar G ℂ) ∈ S
  · have δ := Finset.sum_eq_single_of_mem
      (f := fun χ : AddChar G ℂ =>
        if χ = 0 then (Fintype.card G : ℂ) * (r : ℂ) else 0)
      0 h (fun _ _ hn => ite_eq_right hn)
    rw [ite_eq_left h,δ,ite_eq_left rfl]
  · have δ : (∑ χ ∈ S, if χ = 0 then (Fintype.card G : ℂ) * (r : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro χ hχ
      exact ite_eq_right fun (e : χ = 0) => h (e ▸ hχ)
    rw [ite_eq_right h,δ]

omit [DecidableEq G] in
theorem negative_avoids {r : ℝ}
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G) :
    avoids (Fintype.card G) (negativePowers G r) := by
  classical
  intro S hS hU m mp mn e
  have sp : 0 < S.card := Finset.card_pos.mpr hS
  have sn : S.card < Fintype.card G := by
    have u : S ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ S,?_⟩
      intro a
      apply hU
      exact Finset.ext fun χ => ⟨fun _ => Finset.mem_univ χ,fun hχ => a hχ⟩
    simpa only [Finset.card_univ,AddChar.card_eq] using Finset.card_lt_card u
  rw [weight_read G r S] at e
  by_cases hz : (0 : AddChar G ℂ) ∈ S
  · rw [ite_eq_left hz] at e
    apply reverse_gap h sp sn mp mn
    exact_mod_cast e
  · rw [ite_eq_right hz,sub_zero] at e
    apply gap h sp sn mn
    exact_mod_cast e

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
