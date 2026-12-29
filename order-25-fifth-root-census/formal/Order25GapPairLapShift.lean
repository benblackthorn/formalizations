module

public import Order25GapPairLapRank
public import Order25GapPairLapPotential
import Order25GapPairLapForce
import Order25GapPairRanks

public section

/- The same placed board at the same supplied unit, conjugate to the
   actual mate. This is not simultaneous conjugacy over all units. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_zero tone_add)

/-- Multiply the Fourier modes by their accumulated path phases at exponent multiplier u. -/
def tiltMap (z : Params) (u : F) : Modes ≃ₗ[ℂ] Modes where
  toFun x a w := tone (payment z u a w) * x a w
  invFun x a w := tone (-(payment z u a w)) * x a w
  left_inv x := by
    funext a w
    change tone (-(payment z u a w)) * (tone (payment z u a w) * x a w) = x a w
    rw [← mul_assoc,← tone_add,neg_add_cancel,tone_zero,one_mul]
  right_inv x := by
    funext a w
    change tone (payment z u a w) * (tone (-(payment z u a w)) * x a w) = x a w
    rw [← mul_assoc,← tone_add,add_neg_cancel,tone_zero,one_mul]
  map_add' x y := by
    funext a w
    exact mul_add (tone (payment z u a w)) (x a w) (y a w)
  map_smul' c x := by
    funext a w
    exact mul_left_comm (tone (payment z u a w)) c (x a w)

theorem at_output (z : Params) (u : F) (hu : u ≠ 0) (x : Modes) (a c : Axis) :
    tiltMap z u (pull (small z) u x) a (outFreq u a c) =
      packed false u (tiltMap z u x) a (outFreq u a c) := by
  change tone (payment z u a (outFreq u a c)) * pull (small z) u x a (outFreq u a c) = _
  simp only [pull,packed,dest_out u hu,show tilt false=0 by rfl,mul_zero,zero_mul,
    neg_zero,tone_zero,one_mul]
  rw [← mul_assoc,← tone_add,payment_step z u hu]; rfl

theorem conjugacy (z : Params) (u : F) (hu : u ≠ 0) (x : Modes) :
    tiltMap z u (pull (small z) u x) = packed false u (tiltMap z u x) := by
  funext a w
  have e := at_output z u hu x a (dest u a w)
  rw [out_dest u hu] at e
  exact e

theorem live_iff (z : Params) (x : Modes) :
    x ∈ Active (small z) ↔ tiltMap z 1 x ∈ oneClock false := by
  rw [active_iff,visible_iff _ 1 one_ne_zero,one_iff,← conjugacy z 1 one_ne_zero]
  exact ⟨fun e => congrArg (tiltMap z 1) e,fun e => (tiltMap z 1).injective e⟩

/-- Identify the primary solutions of the three-term family with those at zero phase. -/
def liveMap (z : Params) : ↥(Active (small z)) ≃ₗ[ℂ] ↥(oneClock false) where
  toFun x := ⟨tiltMap z 1 x.val,(live_iff z x.val).mp x.property⟩
  invFun x := ⟨(tiltMap z 1).symm x.val,by
    rw [live_iff,(tiltMap z 1).apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((tiltMap z 1).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((tiltMap z 1).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (tiltMap z 1) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (tiltMap z 1) c x.val)

theorem real_values (z : Params) : defect ℝ phase (shifted z) = 64 := by
  rw [← shifted_slot]
  have e : defect ℝ phase (matrix (small z)) + 49 = 64 + 49 := by
    rw [measured,(liveMap z).finrank_eq,Reset.single_size]
  exact Nat.add_right_cancel e

theorem shifted_signed (z : Params) :
    signed phase (shifted z) = if z=(0,0,0) then 24 else 48 := by
  rw [signed,real_values,rational_values]
  by_cases h : z=(0,0,0)
  · rw [ite_eq_left h,ite_eq_left h]; decide
  · rw [ite_eq_right h,ite_eq_right h]; decide

theorem normalized (b : Eight) :
    signed phase (matrix (normal b)) = 48 ↔
      b = lift3 (keep3 b) ∧ keep3 b ≠ (0,0,0) := by
  refine ⟨forced_triple b,?_⟩
  rintro ⟨e,ne⟩
  rw [e,lift_eq,shifted_slot,shifted_signed,ite_eq_right ne]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
