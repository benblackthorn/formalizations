module

public import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod

/-! Derive the exponent cocycle for one step of a projective translation. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

open scoped ComplexConjugate

/-- Exponent cocycle after dividing each row by its original column-0
    entry. Arbitrary complex input gains have cancelled, not been assumed
    to be powers of the positive generator. -/
theorem normal_step {X : Expo} (h : RowArm (table X)) :
    ∃ (T : Equiv.Perm Axis) (w : Axis → F), w (0,0) = 0 ∧
      (∃ j, w j ≠ 0) ∧ ∀ i j, normal X (T i) j = normal X i j + w j := by
  obtain ⟨T,a,v,ha,_,⟨j,k,hjk⟩,h⟩ := h
  let Y : Expo := fun i t => X (T i) t
  have he (i t : Axis) : tone (Y i t) = tone (X i t)*a i*v t := h i t
  obtain ⟨α,β,hβ⟩ := gain_split he
  let w := fun t => β t - β (0,0)
  have ns : ∃ t, w t ≠ 0 := by
    by_contra hn
    have hw (t : Axis) : β t = β (0,0) :=
      sub_eq_zero.mp (by by_contra hm; exact hn ⟨t,hm⟩)
    have na : a (0,0) ≠ 0 := by
      intro h₀
      have bad := ha (0,0)
      rw [h₀,zero_mul] at bad
      exact zero_ne_one bad
    apply hjk
    apply mul_left_cancel₀ na
    rw [← gain_difference he (0,0) j,← gain_difference he (0,0) k]
    apply congrArg tone
    rw [hβ (0,0) j,hβ (0,0) k,hw j,hw k]
    ring
  refine ⟨T,w,sub_self _,ns,?_⟩
  intro i t
  change Y i t - Y i (0,0) = (X i t - X i (0,0)) + (β t - β (0,0))
  rw [hβ i t,hβ i (0,0)]
  ring

end LegendrePairs.Order25.Lines
