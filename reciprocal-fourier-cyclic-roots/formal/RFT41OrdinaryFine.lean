module

public import RFT41OrdinaryTemplate

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Dimension times the chosen subdivision width. -/
noncomputable abbrev radiusQ (k n : ℕ) : ℝ := (n : ℝ) * widthQ k

theorem radius_ge (k n : ℕ) : 0 ≤ radiusQ k n :=
  mul_nonneg (Nat.cast_nonneg _) (width_pos k).le

theorem radius_next (k n : ℕ) : radiusQ k (n + 1) = radiusQ k n + widthQ k := by
  simp [radiusQ, add_mul]

/-- Every generator needed in the refined universal simplex has
coordinate diameter at most n/(k+1), not just the boundary generators. -/
theorem tiled_mesh (k n : ℕ) : tiled.{u} k n ∈ meshQ n n (radiusQ k n) := by
  induction n with
  | zero =>
    rw [tiled_zero]
    exact thin_constant 0 0 _ k (radius_ge k 0) _
  | succ m ih =>
    rw [tiled_succ]
    apply Submodule.sub_mem
    · exact thin_constant (m + 1) (m + 1) _ k (radius_ge k (m + 1)) _
    · rw [radius_next]
      exact total_thin (m + 1) m k (radiusQ k m) _
        (refined_boundary m (tileQ k) _ (radius_ge k m) ih)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
