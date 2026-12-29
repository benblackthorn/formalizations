module

public import Order25GapPairAngular
import Order25GapPairPulse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/- The Fourier polynomial does not vanish at −1. A −1 eigenvector for the mate excludes that
polynomial for the mate and the witness. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

open Polynomial
open Spectral (Grid Mat kernel action)

export LegendrePairs.Order25.FifthCensus.GapData (fourier)

theorem excluded : fourier.eval (-1) ≠ 0 := by
  simp only [fourier,eval_mul,eval_pow,eval_sub,eval_X,eval_one]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

theorem has_root (M : Mat) (x : Grid → ℂ) (hx : x ≠ 0)
    (h : action M x = -x) : M.charpoly.eval (-1) = 0 := by
  rw [Matrix.eval_charpoly]
  let U : Mat := Matrix.scalar Grid (-1:ℂ) - M
  let N : Mat := Matrix.of fun i _ => x i
  have e : M * N = -N := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    exact congrFun h i
  have kill : U * N = 0 := by
    unfold U
    rw [sub_mul,map_neg,map_one,neg_mul,one_mul,e,sub_self]
  by_contra nz
  have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (isUnit_iff_ne_zero.mpr nz)
  obtain ⟨u,hu⟩ := unit
  have nn : N = 0 := by
    rw [← hu] at kill
    calc
      N = (u.inv * u.val) * N := by rw [u.inv_val,one_mul]
      _ = u.inv * (u.val * N) := mul_assoc _ _ _
      _ = 0 := by rw [kill,mul_zero]
  apply hx
  funext i
  exact congrArg (fun V : Mat => V i (origin,origin)) nn

theorem mate_root : (angular phase mate 1).charpoly.eval (-1) = 0 := by
  rw [← mate_slots,on_slots]
  exact has_root (kernel false 1) Pulse.vector Pulse.live Pulse.eigen

theorem mate_out : (angular phase mate 1).charpoly ≠ fourier := by
  intro h
  have z := mate_root
  rw [h] at z
  exact excluded z

theorem witness_out : (angular phase witness 1).charpoly ≠ fourier := by
  rw [named_match]
  exact mate_out

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
