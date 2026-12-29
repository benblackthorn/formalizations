module

public import BHT10PrimePlane

public section

/- Same-bit row equations on a sheet whose actual column key is g_s(j).
   Nonzero translation is transitive because the field is prime. -/
noncomputable section

namespace BHT10.Fourier

variable {p : ℕ} [Fact p.Prime]

/-- Each distinct pair of rows has equal Fourier values at the difference of its row labels. -/
@[expose] def equalModes (P : Sheet p) : Prop :=
  ∀ a b : ZMod p, a ≠ b → wave (P a) (a-b) = wave (P b) (a-b)

/-- Additive row and column decomposition read from the first column and first row. -/
@[expose] def strip {p : ℕ} (P : Sheet p) : Prop :=
  ∀ a j, P a j = P a 0 + (P 0 j - P 0 0)

theorem repeat_step {f : ZMod p → ℂ} {d : ZMod p} (hd : d ≠ 0)
    (h : ∀ a, f a = f (a-d)) (a : ZMod p) : f a = f 0 := by
  have hn (n : ℕ) : f ((n : ZMod p) * d) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (h ((n : ZMod p) * d + d)).trans (by rw [add_sub_cancel_right]; exact ih)
  have e := hn (a / d).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] at e
  exact e

theorem same_mode {P : Sheet p} (h : equalModes P) (a d : ZMod p) (hd : d ≠ 0) :
    wave (P a) d = wave (P 0) d := by
  refine repeat_step (f := fun b => wave (P b) d) hd ?_ a
  intro b
  have hb : b ≠ b - d := by
    intro e
    exact hd (by calc
      d = b - (b - d) := (sub_sub_cancel b d).symm
      _ = 0 := by rw [← e, sub_self])
  simpa only [sub_sub_cancel] using h b (b-d) hb

private theorem dc_gap {P : Sheet p} (h : equalModes P) (a j : ZMod p) :
    (P a j : ℂ) - (P 0 j : ℂ) =
      (p : ℂ)⁻¹ * (wave (P a) 0 - wave (P 0) 0) := by
  calc
    _ = back (wave (P a)) j - back (wave (P 0)) j := by simp only [wave, back_ft]
    _ = _ := by
      rw [back, back, ← mul_sub]
      apply congrArg (fun z : ℂ => (p : ℂ)⁻¹ * z)
      unfold ft
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
      · rw [zero_mul, mark_zero, one_mul, one_mul]
      · intro d _ hd
        rw [same_mode h a d hd, sub_self]
      · simp

theorem modes_strip (P : Sheet p) : equalModes P ↔ strip P := by
  constructor
  · intro h a j
    have e := congrArg Complex.re ((dc_gap h a j).trans (dc_gap h a 0).symm)
    simp only [Complex.sub_re, Complex.ofReal_re] at e
    calc
      _ = (P a j - P 0 j) + P 0 j := by ring
      _ = _ := by rw [e]; ring
  · intro h a b hab
    apply sub_eq_zero.mp
    change (∑ j, mark (j * (a-b)) * (P a j : ℂ)) -
      (∑ j, mark (j * (a-b)) * (P b j : ℂ)) = 0
    rw [← Finset.sum_sub_distrib]
    trans (∑ j, mark (j * (a-b))) * ((P a 0 : ℂ) - (P b 0 : ℂ))
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [h a j, h b j]
      simp only [Complex.ofReal_add, Complex.ofReal_sub]
      ring
    rw [ortho, ite_eq_right (sub_ne_zero.mpr hab), zero_mul]

end BHT10.Fourier
