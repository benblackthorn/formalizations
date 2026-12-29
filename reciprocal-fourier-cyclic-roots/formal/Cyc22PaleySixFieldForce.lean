module

public import Cyc22PaleySixFieldStep

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

theorem step_force (r : Five) {q : C22ProjectiveRoot}
    (h : readAt (capWave q) r.rising = readAt (capWave q) r.falling) :
    r.power 1 = 0 ∧ r.power 3 = 0 ∧ r.power 5 = 0 := by
  have h₁ := sub_eq_zero.mpr (jet_equal r.pair_size h 1)
  have h₃ := sub_eq_zero.mpr (jet_equal r.pair_size h 3)
  have h₅ := sub_eq_zero.mpr (jet_equal r.pair_size h 5)
  rw [step_first] at h₁
  have he := (mul_eq_zero.mp h₁).resolve_left (show (-4 : F) ≠ 0 by decide)
  simp only [step_third,he,mul_zero,zero_mul,zero_pow (by decide : 3 ≠ 0),sub_zero] at h₃
  have hy := (mul_eq_zero.mp h₃).resolve_left (show (4 : F) ≠ 0 by decide)
  simp only [step_fifth r he,hy,mul_zero,add_zero] at h₅
  exact ⟨he,hy,(mul_eq_zero.mp h₅).resolve_left (show (-20 : F) ≠ 0 by decide)⟩

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
