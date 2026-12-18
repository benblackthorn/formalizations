module

public import ConductorDescent.Applications.DigitWindows
import Mathlib.Algebra.Field.ZMod

/-!
# A second split for the nineteen-dimensional case

Even with free products in the leading block, excluding every
normalized tail forces all solutions into that block. The lower
system uses exactly the same array, read only up to its smaller
triangular bound.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Every indicated position has only the zero solution of the homogeneous quadratics. -/
@[expose]
def NoPoint (w d : ℕ) (Q : ℕ → Lanes) : Prop := ∀ p < w, ¬Point w p d Q

variable {w p k e l : ℕ} {Q : ℕ → Lanes} {y z : Word}

private theorem lower (hz : Products (k + e) z y)
    (hs : Satisfies w p (triangle (k + e)) 32 Q z)
    (hy : ∀ i < k + e, k ≤ i → y i = 0) :
    Satisfies w p (triangle k) 32 Q z := by
  intro r hr
  rw [← hs r hr, score, score]
  refine Finset.sum_subset (Finset.range_mono (tri_mono (Nat.le_add_right _ _))) ?_
  intro j hj hj'
  obtain ⟨i, hi, a, ha, rfl⟩ := product_index (Finset.mem_range.mp hj)
  have hk : k ≤ i := le_of_not_gt fun h => hj' (Finset.mem_range.mpr (tri_lt h ha))
  rw [hz _ hi a ha, hy i hi hk, zero_mul, mul_zero]

theorem NoTail.descend (h : NoTail w p k e Q) (hx : Point w p (k + e) Q) :
    Point w p k Q := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨y, z, hz, hs, hy⟩ := hx
  obtain ⟨j, hj, hn, he⟩ := last_nonzero hy
  rcases lt_or_ge j k with hl | hl
  · exact ⟨y, z, fun i hi => hz i (by omega), lower hz hs (fun i hi hki => he i hi (by omega)),
      j, hl, hn⟩
  exfalso
  refine h _ _ (hz.scale (y j)⁻¹) (hs.scale _) ⟨j, hl, hj, inv_mul_cancel₀ hn, ?_⟩
  intro i hi hji
  dsimp only
  rw [he i hi hji, mul_zero]

theorem Excluded.no_point (h : Excluded w k e Q 0 l) (hl : space e ≤ l)
    (hg : locked w (k + e) k Q = mask w) : NoPoint w (k + e) Q :=
  fun _ hp => (h.no_tail hl hp).no_point hp (by rw [hg, mask_bit hp])

theorem Excluded.no_point_of_lower (h : Excluded w k e Q 0 l) (hl : space e ≤ l)
    (hlow : NoPoint w k Q) : NoPoint w (k + e) Q :=
  fun _ hp hx => hlow _ hp ((h.no_tail hl hp).descend hx)

end ConductorDescent.DigitCheck
