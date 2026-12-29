module

public import Order25GapPairAction
import Order25GapPairPotential

public section

/- One similarity per prescribed nonzero clock. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Gauge
open LegendrePairs.Order25.Lines (tone tone_add tone_zero)

/-- Multiply each mode by the fifth root prescribed by its phase potential. -/
def shift (u : F) : Modes ≃ₗ[ℂ] Modes where
  toFun x a w := tone (exponent u a w) * x a w
  invFun x a w := tone (-(exponent u a w)) * x a w
  left_inv x := by
    funext a w
    change tone (-(exponent u a w)) * (tone (exponent u a w) * x a w) = x a w
    rw [← mul_assoc,← tone_add,neg_add_cancel,tone_zero,one_mul]
  right_inv x := by
    funext a w
    change tone (exponent u a w) * (tone (-(exponent u a w)) * x a w) = x a w
    rw [← mul_assoc,← tone_add,add_neg_cancel,tone_zero,one_mul]
  map_add' x y := by
    funext a w
    exact mul_add (tone (exponent u a w)) (x a w) (y a w)
  map_smul' c x := by
    funext a w
    exact mul_left_comm (tone (exponent u a w)) c (x a w)

theorem on_output (u : F) (hu : u ≠ 0) (x : Modes) (a z : Axis) :
    shift u (packed true u x) a (outFreq u a z) =
      packed false u (shift u x) a (outFreq u a z) := by
  have step : exponent u a (outFreq u a z) + -(u*cost a z) =
      exponent u z (inFreq u a z) := by
    rw [← forward u hu a z]
    ring
  change tone (exponent u a (outFreq u a z)) * packed true u x a (outFreq u a z) = _
  simp only [packed,dest_out u hu,show tilt false=0 by rfl,show tilt true=1 by rfl,
    mul_one,mul_zero,zero_mul,neg_zero,tone_zero,one_mul]
  rw [← mul_assoc,← tone_add,step]; rfl

theorem intertwine (u : F) (hu : u ≠ 0) (x : Modes) :
    shift u (packed true u x) = packed false u (shift u x) := by
  funext a w
  have e := on_output u hu x a (dest u a w)
  rw [out_dest u hu] at e
  exact e

/-- Conjugate the diagonal change of modes by the blockwise Fourier transform. -/
def fullShift (u : F) : V ≃ₗ[ℂ] V := frame.symm.trans ((shift u).trans frame)

theorem actual (u : F) (hu : u ≠ 0) (X : V) :
    fullShift u (actOn (board true u) X) = actOn (board false u) (fullShift u X) := by
  change unpack (shift u (pack (actOn (board true u) X))) =
    actOn (board false u) (unpack (shift u (pack X)))
  rw [packed_read true u hu,intertwine u hu,all_input false u hu]

end LegendrePairs.Order25.FifthCensus.GapPair.Gauge
end
