module

public import BHC5BalanceTensor
public import BHP3OrderedCells

public import BHSecantPhysicalStatement
public import BHSecantOrbitBase

import BHMainPlantBox
import BHC5LiteralClock
import BHP12TransposeRanks

/-! The Fourier action uses the transpose of the printed matrix with the
coordinates exchanged on both axes. The marked slot is fixed by both swaps. -/

public section

namespace Butson.Secant

open FourierLetter SheetMeasure DirectionLaw
open BHP12Block (back turn)
open BHP3Rect.Numbered (rows)
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

private theorem character_sum (a b : ZMod p) :
    (∑ x : ZMod p, tone (positive p) (a * x + b)) =
      (if a = 0 then (p : ℂ) else 0) * tone (positive p) b := by
  simp only [tone_add (positive_primitive p), ← Finset.sum_mul, tone_sum (positive_primitive p)]

private theorem off_diagonal (F : Family p) (t a r b : ZMod p) (hne : (t, a) ≠ (r, b)) :
    (∑ j, seed (positive p) F (t, a) j * conj (seed (positive p) F (r, b) j)) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  trans ∑ l : ZMod p, (if F l t - F l r = 0 then (p : ℂ) else 0) *
    tone (positive p) ((a - b) * l)
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← character_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [seed, Matrix.of_apply, expo, Partial.tone_neg (positive_primitive p),
      ← tone_add (positive_primitive p)]
    congr 1
    ring
  · by_cases h : t = r
    · subst r
      have hab : a ≠ b := fun e => hne (by rw [e])
      simp only [sub_self, ite_true, ← Finset.mul_sum, tone_sum (positive_primitive p),
        ite_eq_right (sub_ne_zero.mpr hab), mul_zero]
    · apply Finset.sum_eq_zero
      intro l _
      rw [ite_eq_right (sub_ne_zero.mpr ((F l).injective.ne h)), zero_mul]

/-- Orthogonality and unimodularity for the seed in the coordinates of the modes. -/
theorem seed_balanced (F : Family p) : Physical.Balanced (seed (positive p) F) := by
  have flat (i j : Axis p) :
      seed (positive p) F i j * conj (seed (positive p) F i j) = 1 := by
    simp only [seed, Matrix.of_apply, Partial.tone_neg (positive_primitive p),
      ← tone_add (positive_primitive p), add_neg_cancel]
    simp [tone]
  refine BHMain.Box.balanced ⟨flat, ?_, ?_⟩
  · intro i
    simp_rw [flat]
    simp
  · rintro ⟨t, a⟩ ⟨r, b⟩ hne
    exact off_diagonal F t a r b hne

/-- Every coefficient of the internal seed is a p-th root. -/
theorem seed_entries (F : Family p) (i j : Axis p) : seed (positive p) F i j ^ p = 1 :=
  phase_order (positive_primitive p) (expo F i j)

private theorem turned {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : Physical.Balanced A) (e : Equiv.Perm I) : Physical.Balanced (turn e e A) := by
  refine ⟨fun i j => h.flat (e j) (e i), ?_, ?_⟩
  · intro i k
    refine (Equiv.sum_comp e (fun j => A j (e i) * conj (A j (e k)))).trans ?_
    simpa only [e.injective.eq_iff] using h.cols (e i) (e k)
  · intro i k
    refine (Equiv.sum_comp e (fun j => A (e i) j * conj (A (e k) j))).trans ?_
    simpa only [e.injective.eq_iff] using h.rows (e i) (e k)

private theorem scaled {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (h : Physical.Balanced A) :
    back (Fintype.card I : ℂ)⁻¹ A * A = 1 := by
  have ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  trans (Fintype.card I : ℂ)⁻¹ * ∑ j, A j k * conj (A j i)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [back, Matrix.of_apply]
    ring
  · rw [h.cols k i]
    by_cases e : i = k
    · rw [ite_eq_left e.symm, ite_eq_left e, inv_mul_cancel₀ ne]
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e, mul_zero]

variable (π : Equiv.Perm (ZMod p))

private theorem printed :
    matrix π = turn (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (seed (positive p) (Orbit.blocks π)) := by
  ext ⟨s, a⟩ ⟨t, j⟩
  change tone (positive p) (s * t + a * (if s = 0 then π j else j)) =
    tone (positive p) (t * s + a * Orbit.blocks π s j)
  rw [mul_comm s t]
  by_cases hs : s = 0 <;> simp [Orbit.blocks, hs]

/-- The literal matrix is Butson at level p. -/
theorem matrix_butson :
    Physical.Balanced (matrix π) ∧ ∀ i j, matrix π i j ^ p = 1 := by
  rw [printed]
  exact ⟨turned (seed_balanced _) _, fun i j => seed_entries _ (j.2, j.1) (i.2, i.1)⟩

/-- The initial transpose and both coordinate swaps preserve the full tangent rank. -/
theorem matrix_rank {K : Type} [Field K] (σ : K →+* ℂ) :
    Module.finrank K (rows σ (matrix π)) =
      Module.finrank K (rows σ (seed (positive p) (Orbit.blocks π))) := by
  have ne : (Fintype.card (Axis p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (BHP12Block.ranks σ (inv_ne_zero ne) (scaled (seed_balanced _))
    (scaled (matrix_butson π).1) _ _ (printed π) (0, 0) rfl rfl).1

end Butson.Secant
