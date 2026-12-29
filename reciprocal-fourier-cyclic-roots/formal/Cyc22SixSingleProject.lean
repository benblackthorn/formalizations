module

public import Cyc22SixSingleData

/-! Project the actual nine equations without reducing the unknown coefficients. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

private theorem combine (q : C22ProjectiveRoot) (w a t : F) :
    capWave q (w*a) * capWave q (w*t) = capWave q (w*(a+t)) := by
  rw [← capWave_add, mul_add]

private theorem missing_signal (q : C22ProjectiveRoot) {M : Finset F} {y t : F}
    (C : F → ℂ) (h : ∀ r ∈ M, r - y + t ≠ 0) :
    (∑ w : F, signal q M y C w * capWave q (w*t)) = 0 := by
  simp only [signal, Finset.sum_mul, mul_assoc, combine]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r hr
  rw [← Finset.mul_sum, capWave_sum q (h r hr), mul_zero]

private theorem project (q : C22ProjectiveRoot) {M D : Finset F} {y k t : F}
    (C : F → ℂ) (b : ℂ) (h : ∀ r ∈ M, r - y + t ≠ 0) :
    (∑ w : F, residueError q M D y k C b w * capWave q (w*t)) =
      moment q D t + 2*b * moment q D (k+t) - b * (∑ w : F, capWave q (w*(k+t))) := by
  have hterm (w : F) : residueError q M D y k C b w * capWave q (w*t) =
      digit D w * capWave q (w*t) + 2*b * (digit D w * capWave q (w*(k+t))) -
      signal q M y C w * capWave q (w*t) - b * capWave q (w*(k+t)) := by
    rw [residueError, ← combine]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [missing_signal q C h, sub_zero, moment]

private theorem two_holes (q : C22ProjectiveRoot) {l : F} (hl : l ≠ 0) (t : F)
    (f : F → ℂ) (h : ∀ w, w ≠ 0 → w ≠ l → f w = 0) :
    (∑ w : F, f w * capWave q (w*t)) = f 0 + f l * capWave q (l*t) := by
  have H (w : F) : f w * capWave q (w*t) =
      (if w = 0 then f 0 else 0) + (if w = l then f l * capWave q (l*t) else 0) := by
    by_cases h₀ : w = 0
    · subst w
      simp [hl.symm, capWave_zero]
    by_cases h₁ : w = l
    · subst w
      simp [hl]
    simp [h₀, h₁, h w h₀ h₁]
  rw [Finset.sum_congr rfl (fun w (_ : w ∈ (Finset.univ : Finset F)) => H w)]
  simp [Finset.sum_add_distrib]

/-- The unshortened projection also keeps the second minority row. -/
theorem projected_raw (q : C22ProjectiveRoot) {M D : Finset F} {y k l t : F}
    {C : F → ℂ} {b : ℂ} (hl : l ≠ 0) (ho : OldEquations q M D y k l C b)
    (ht : ∀ r ∈ M, r - y + t ≠ 0) :
    residueError q M D y k C b 0 + residueError q M D y k C b l * capWave q (l*t) =
      moment q D t + 2*b * moment q D (k+t) - b * (∑ w : F, capWave q (w*(k+t))) :=
  (two_holes q hl t (residueError q M D y k C b) ho).symm.trans
    (project q (D := D) (k := k) C b ht)

/-- Both hole values come from the original residual, with a plus sign on 2b. -/
theorem projected_line (q : C22ProjectiveRoot) {M D : Finset F} {y k l t : F}
    {C : F → ℂ} {b : ℂ} (hl : l ≠ 0) (ho : OldEquations q M D y k l C b)
    (ht : Missing M y k t) :
    residueError q M D y k C b 0 + residueError q M D y k C b l * capWave q (l*t) =
      moment q D t + 2*b * moment q D (k+t) := by
  rw [projected_raw q hl ho ht.2, capWave_sum q ht.1, mul_zero, sub_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
