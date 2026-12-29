module

public import BHP8PeakBounds

public section

/- Nonidentity components: k=1,3 share a trace; k=2 does not have
   the reflected sign. All are strictly below 36 in absolute value. -/
noncomputable section
namespace BHP8.Peak

/-- Uniform upper bound for the absolute normalized trace off the identity sector. -/
@[expose] def rho : ℝ := 7/9
/-- Normalized trace for all three nonidentity sectors of the circle model. -/
@[expose] def other (s : ℝ) := (16 - 12*s)/36
/-- Normalized joint trace with opposite signs on the two rotation coordinates. -/
@[expose] def opposite (s t : ℝ) := (10 - 12*s + 12*t)/36
/-- Normalized joint trace on the finite half-turn sector. -/
@[expose] def second (s t : ℝ) := (28 - 12*(s+t))/36

/-- Common circle moment from a nonidentity sector. -/
@[expose] def cyclicTail (r : ℕ) := avg fun s => other s ^ r
/-- Common two-rotation moment from either odd clock sector. -/
@[expose] def oddTail (r : ℕ) := duo fun s t => opposite s t ^ r
/-- Two-rotation moment from the nonzero even clock sector. -/
@[expose] def evenTail (r : ℕ) := duo fun s t => second s t ^ r

private theorem tail2 {F : ℝ → ℝ → ℝ} (r : ℕ)
    (hc : Regular (fun s t => F s t ^ r))
    (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F s t| ≤ rho) :
    |duo (fun s t => F s t ^ r)| ≤ rho ^ r := by
  have hcst (c : ℝ) : Regular (fun _ _ => c) :=
    ⟨fun _ => continuous_const, continuous_const⟩
  have pairwise (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      -(rho^r) ≤ F s t ^ r ∧ F s t ^ r ≤ rho^r := by
    apply abs_le.mp
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm s hs t ht) r
  have l := duo_mono (hcst (-(rho^r))) hc (fun s hs t ht => (pairwise s hs t ht).1)
  have u := duo_mono hc (hcst (rho^r)) (fun s hs t ht => (pairwise s hs t ht).2)
  rw [duo_const] at l
  rw [duo_const] at u
  exact abs_le.mpr ⟨l,u⟩

theorem tails (r : ℕ) :
    |cyclicTail r| ≤ rho^r ∧ |oddTail r| ≤ rho^r ∧ |evenTail r| ≤ rho^r := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous (fun s => other s ^ r) := by unfold other; fun_prop
    have point (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        -(rho^r) ≤ other s ^ r ∧ other s ^ r ≤ rho^r := by
      apply abs_le.mp
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold other rho
      exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have l := avg_mono (f := fun _ => -(rho^r)) continuous_const hc (fun s h => (point s h).1)
    have u := avg_mono (g := fun _ => rho^r) hc continuous_const (fun s h => (point s h).2)
    rw [avg_const] at l
    rw [avg_const] at u
    exact abs_le.mpr ⟨l,u⟩
  · refine tail2 (F := opposite) r (affine (a := fun s => (10-12*s)/36)
      (b := fun t => 12*t/36) (by fun_prop) (by fun_prop) (K := opposite)
      (by intros; unfold opposite; ring) r) ?_
    intro s hs t ht
    unfold opposite rho
    exact abs_le.mpr ⟨by linarith [hs.2,ht.1], by linarith [hs.1,ht.2]⟩
  · refine tail2 (F := second) r (affine (a := fun s => (28-12*s)/36)
      (b := fun t => -12*t/36) (by fun_prop) (by fun_prop) (K := second)
      (by intros; unfold second; ring) r) ?_
    intro s hs t ht
    unfold second rho
    exact abs_le.mpr ⟨by linarith [hs.2,ht.2], by linarith [hs.1,ht.1]⟩

end BHP8.Peak
end
