module

public import Cyc22EraseSlopeColumns
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

/- Work on row vectors against the transposed table. A zero
   kernel makes every standard row attainable. The resulting
   left inverse proves det≠0 without any numerical minor. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Linear map of row vectors given by right multiplication by the matrix. -/
@[expose] def rowMap (M : Matrix Tag Tag ℂ) : (Tag → ℂ) →ₗ[ℂ] (Tag → ℂ) where
  toFun x j := ∑ i, x i*M i j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' s x := by
    funext j
    change (∑ i, (s*x i)*M i j) = s*(∑ i, x i*M i j)
    simp only [Finset.mul_sum,mul_assoc]

theorem row_regular (M : Matrix Tag Tag ℂ)
    (ker : ∀ x, rowMap M x = 0 → x = 0) : M.det ≠ 0 := by
  have inj : Function.Injective (rowMap M) := by
    intro u v h
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub,h,sub_self]
  have onto : Function.Surjective (rowMap M) := LinearMap.injective_iff_surjective.mp inj
  let row (i : Tag) : Tag → ℂ := Classical.choose (onto ((1 : Matrix Tag Tag ℂ) i))
  let N : Matrix Tag Tag ℂ := Matrix.of row
  have inv : N * M = 1 := by
    ext i j
    have e : rowMap M (row i) = (1 : Matrix Tag Tag ℂ) i :=
      Classical.choose_spec (onto _)
    rw [Matrix.mul_apply]
    exact congrFun e j
  intro zero
  have e := congrArg Matrix.det inv
  rw [Matrix.det_mul,zero,mul_zero,Matrix.det_one] at e
  exact zero_ne_one e

namespace Partials

variable (p : Partials) (c : Choice q k h w)

theorem homogeneous (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (x : Tag → ℂ)
    (hx : rowMap (p.atTable c) x = 0) : x = 0 := by
  let z : Tag → Poly := fun i => scalar (x i)
  have kill (j : Tag) : pt q h w (p.blend 0 z (trimmed c j)) = 0 := by
    rw [p.applied,zero_mul,zero_add,map_sum]
    refine Eq.trans ?_ (congrFun hx j)
    change (∑ i, pt q h w (z i * p.dx (col i) (trimmed c j))) =
      ∑ i, x i * p.atTable c i j
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,at_entry]
    exact congrArg (fun s => s*pt q h w (p.dx (col i) (trimmed c j))) (pt_c q h w (x i))
  let v := p.probeAt c 0 z kill
  have zero : v.d vs = 0 := by
    change pt q h w (p.blend 0 z vs) = 0
    rw [p.read_base,map_zero]
  funext i
  have e := v.all_zero m hq data zero (col i)
  change pt q h w (p.blend 0 z (varAt (col i))) = 0 at e
  rw [p.read_column] at e
  exact (pt_c q h w (x i)).symm.trans e

theorem base_nonzero (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) : pt q h w (p.table c).det ≠ 0 := by
  rw [(pt q h w).map_det]
  exact row_regular (p.atTable c) (p.homogeneous c m hq data)

end Partials

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
