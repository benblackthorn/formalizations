module

public import Cyc22DigitsLabelCentralFlatJetResponse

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

/-- Left quadratic moment expression in the six components. -/
abbrev Six.qL (m : Six) := 8*(m.ss - 3*m.p)
/-- Right quadratic moment expression with the displacement correction. -/
abbrev Six.qR (m : Six) := 8*(m.ss - 3*m.p - m.s + m.w)
/-- Left cubic moment expression in the six components. -/
abbrev Six.uL (m : Six) := 5*(2*m.sss - 9*m.sp)
/-- Right cubic moment expression with the displacement correction. -/
abbrev Six.uR (m : Six) :=
  5*(2*m.sss - 9*m.sp - 3*m.ss + 18*m.p - 3*m.s + 2*m.w)
/-- Left mixed expression in the quadratic and cubic components. -/
abbrev Six.rL (m : Six) := 8*(m.ss - 3*m.p + m.sss - 3*m.sp)
/-- Right mixed expression in the quadratic and cubic components. -/
abbrev Six.rR (m : Six) := 8*(m.sss - 3*m.sp - 3*m.p + m.w)
/-- Binomial combination of components through the squared sum. -/
abbrev Six.b2 (m : Six) := m.w + 2*m.s + m.ss
/-- Binomial combination of components through the cubed sum. -/
abbrev Six.b3 (m : Six) := m.w + 3*m.s + 3*m.ss + m.sss

theorem dot_k0 (m : Six) : m.dot kZero = m.w := by simp [Six.dot]

theorem dot_k1 {m : Six} (h : m.w = 0) (δ : F) :
    m.dot (kOne δ) = -(δ*m.s) := by
  simp only [Six.dot,h]
  ring

theorem dot_k2 (m : Six) (δ X Y : F) :
    m.dot (kTwo δ X Y) = 8*δ^2*m.b2 + m.qL*X + m.qR*Y := by
  simp only [Six.dot,Six.b2,Six.qL,Six.qR]
  ring

theorem dot_k3 (m : Six) (δ X Y A B : F) :
    m.dot (kThree δ X Y A B) =
      -40*δ^3*m.b3 - 15*δ*(m.rL*X+m.rR*Y) + 6*(m.uL*A-m.uR*B) := by
  simp only [Six.dot,Six.b3,Six.rL,Six.rR,Six.uL,Six.uR]
  ring

/-- These are necessary conditions, not an inverse lift.
Only y has been translated to mean zero. -/
structure PinJets (m : Six) (y t : Labels) : Prop where
  lead : m.w = 0
  drift : mean t*m.s = 0
  second : 8*(mean t)^2*m.b2 + m.qL*sqr y + m.qR*sqr t = 0
  third : -40*(mean t)^3*m.b3 - 15*mean t*(m.rL*sqr y+m.rR*sqr t) +
    6*(m.uL*cub y-m.uR*cub t) = 0

variable {y t : Labels} {N : Keys}

theorem jets_of_border (hy : Clean y) (ht : Clean t) (hm : mean y = 0)
    (he : signedBorder N y t 0 1 = 0) : PinJets (sixOf N) y t := by
  have h := border_tests hy ht he
  have h₀ := test_dot h 0 kZero (term_zero y t)
  have h₁ := test_dot h 1 _ (term_one hm t)
  have h₂ := test_dot h 2 _ (term_two hm t)
  have h₃ := test_dot h 3 _ (term_three hm t)
  rw [dot_k0] at h₀
  rw [dot_k1 h₀,neg_eq_zero] at h₁
  rw [dot_k2] at h₂
  rw [dot_k3] at h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

theorem centred_read {m : Six} (h : PinJets m y t) (ht : mean t = 0) :
    m.qL*sqr y+m.qR*sqr t = 0 ∧ m.uL*cub y = m.uR*cub t := by
  have hh := h.second
  have hk := h.third
  simp only [ht,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    mul_zero,zero_mul,zero_add,sub_zero] at hh hk
  exact ⟨hh,sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (by decide))⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
