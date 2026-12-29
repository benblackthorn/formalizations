module

public import BHP3GridEncode

public section

/- Assemble an operator linearly from all the proposed entries. -/
namespace BHP3Rect.Paired

/-- Linear assembly of the scalar and triple blocks from their independent coefficients. -/
noncomputable def coded (χ : Phase ℂ) : Budget →ₗ[ℂ] (Vec →ₗ[ℂ] Vec) where
  toFun x := stitch (fillS x) (fillT χ x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change stitch (fillS (x+y)) (fillT χ (x+y)) z =
      stitch (fillS x) (fillT χ x) z + stitch (fillS y) (fillT χ y) z
    apply same_cells
    · intro i
      simp only [Pi.add_apply, stitch_solo, fillS_add, add_mul, Finset.sum_add_distrib]
    · intro i
      have h (u v : Vec) : colAt (u+v) i = colAt u i + colAt v i := rfl
      simp only [h, stitch_col, fillT_add, Matrix.add_mulVec, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change stitch (fillS (c • x)) (fillT χ (c • x)) z =
      c • stitch (fillS x) (fillT χ x) z
    apply same_cells
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, stitch_solo, fillS_scale,
        mul_assoc, Finset.mul_sum]
    · intro i
      have h (u : Vec) : colAt (c • u) i = c • colAt u i := rfl
      simp only [h, stitch_col, fillT_scale, Matrix.smul_mulVec, Finset.smul_sum]

theorem coded_val (χ : Phase ℂ) (x : Budget) :
    coded χ x = stitch (fillS x) (fillT χ x) := by rfl

end BHP3Rect.Paired
