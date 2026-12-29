module

public import Cyc22DigitsLabelCentralFlatJetCubicRoots

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Ratio of the negated left quadratic expression to the right one. -/
abbrev Six.ratio (m : Six) := fastRatio (-m.qL) m.qR

/-- Unit ratio with equal nonzero side terms and a recorded bend. -/
abbrev BendPass (N : Keys) (m : Six) :=
  m.ratio = 1 ∧ m.uL = m.uR ∧ m.uR ≠ 0 ∧ BendRecord N

/-- Conditional rim and bend checks according to the fifth power of the ratio. -/
abbrev SlopePass (N : Keys) (m : Six) :=
  (m.ratio^5 ≠ 1 → m.uL ≠ 0 ∧ m.uR ≠ 0) ∧
  (m.ratio^5 = 1 → RimRecord N m.ratio ∧
    (m.uL^2 = m.ratio^3*m.uR^2 → BendPass N m))

/-- This finite sign assertion does not mention row labels.
A pair satisfying the jets supplies the two nonvanishing guards. -/
abbrev RegularPass (N : Keys) (m : Six) :=
  m.s ≠ 0 ∧ (m.qL ≠ 0 → m.qR ≠ 0 → SlopePass N m)

variable {m : Six} {y t : Labels} {N : Keys}

theorem slope_split (hw : m.w = 0) (hs : m.s ≠ 0) : m.qL ≠ m.qR := by
  have he : m.qL - m.qR = 8*m.s := by rw [Six.qL,Six.qR,hw]; ring
  exact sub_ne_zero.mp (he.symm ▸ mul_ne_zero (by decide : (8 : F) ≠ 0) hs)

theorem slope_ratio (hy : Clean y) (ht : Clean t) (hp : RegularPass N m)
    (hw : m.w = 0) (hq : m.qL*sqr y + m.qR*sqr t = 0) :
    SlopePass N m ∧ sqr t = m.ratio*sqr y := by
  have hh := slope_split hw hp.1
  have hl : m.qL ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_add] at hq
    exact hh (hz.trans ((mul_eq_zero.mp hq).resolve_right (shape ht).1).symm)
  have hr : m.qR ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hq
    exact mul_ne_zero hl (shape hy).1 hq
  refine ⟨hp.2 hl hr,?_⟩
  apply mul_left_cancel₀ hr
  calc
    _ = -(m.qL*sqr y) := eq_neg_of_add_eq_zero_right hq
    _ = _ := by rw [← mul_assoc,mul_comm m.qR,Six.ratio,fast_right hr,neg_mul]

theorem same_fifth {x z : F} (hx : x ≠ 0) (hz : z ≠ 0)
    (he : x^5 = -1 ↔ z^5 = -1) : x^5 = z^5 := by
  rcases C22Digits.Center.marks hx with ⟨h,_⟩|⟨h,_⟩ <;>
    rcases C22Digits.Center.marks hz with ⟨k,_⟩|⟨k,_⟩ <;>
      rw [h,k] at he ⊢ <;> revert he <;> decide

theorem slope_square (hy : Clean y) (ht : Clean t) (hp : SlopePass N m)
    (hq : sqr t = m.ratio*sqr y) (hu : m.uL*cub y = m.uR*cub t) :
    m.ratio^5 = 1 := by
  by_contra he
  obtain ⟨hl,hr⟩ := hp.1 he
  have hz : cub y = 0 ↔ cub t = 0 := by
    constructor
    · intro h
      rw [h,mul_zero] at hu
      exact (mul_eq_zero.mp hu.symm).resolve_left hr
    intro h
    rw [h,mul_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_left hl
  have hs := same_fifth (shape hy).1 (shape ht).1
    ((shape hy).2.1.symm.trans (hz.trans (shape ht).2.1))
  apply he
  apply mul_right_cancel₀ (pow_ne_zero 5 (shape hy).1)
  rw [one_mul,← mul_pow,← hq,hs]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
