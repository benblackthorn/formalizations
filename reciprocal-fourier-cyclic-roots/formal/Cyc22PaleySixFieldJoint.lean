module

public import Cyc22PaleySixFieldConv
public import Cyc22PaleySixFieldIndex1
public import Cyc22PaleySixFieldIndex2
public import Cyc22PaleySixFieldIndex3
public import Cyc22PaleySixFieldIndex4
public import Cyc22PaleySixFieldIndex5

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

variable (r : Five)

theorem joint_second :
    jet 2 r.major - jet 2 r.minor = 20*(r.power 2-r.power 1^2) := by
  simp only [major,minor,jet_append,jet_mix_two,
    jet_one_0,jet_one_1,jet_one_2,
    jet_two_0,jet_two_1,jet_two_2,
    jet_three_0,jet_three_1,jet_three_2,
    jet_four_0,jet_four_1,jet_four_2,
    jet_five_0,jet_five_1,jet_five_2]
  ring

theorem joint_fourth :
    jet 4 r.major - jet 4 r.minor =
      -108*r.power 1^4 + 96*r.power 2^2 + 112*r.power 1*r.power 3 - 100*r.power 4 := by
  simp only [major,minor,jet_append,jet_mix_four,
    jet_one_0,jet_one_1,jet_one_2,jet_one_3,jet_one_4,
    jet_two_0,jet_two_1,jet_two_2,jet_two_3,jet_two_4,
    jet_three_0,jet_three_1,jet_three_2,jet_three_3,jet_three_4,
    jet_four_0,jet_four_1,jet_four_2,jet_four_3,jet_four_4,
    jet_five_0,jet_five_1,jet_five_2,jet_five_3,jet_five_4]
  ring

/-- The same five shifted tones are present at both orders. -/
theorem joint_force {q : C22ProjectiveRoot}
    (h : readAt (capWave q) r.major = readAt (capWave q) r.minor) :
    r.power 2 = r.power 1^2 ∧
      2*r.power 1*r.power 3-r.power 1^4-r.power 4 = 0 := by
  have h₂ := sub_eq_zero.mpr (jet_equal r.joint_size h 2)
  have h₄ := sub_eq_zero.mpr (jet_equal r.joint_size h 4)
  rw [joint_second] at h₂
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left
    (show (20 : F) ≠ 0 by decide))
  rw [joint_fourth,he,show (-108 : F) = 2 by decide,
    show (96 : F) = 8 by decide,show (112 : F) = 2 by decide,
    show (100 : F) = 1 by decide] at h₄
  refine ⟨he,?_⟩
  have char11 : (11 : F) = 0 := by decide
  linear_combination h₄ - (r.power 1)^4 * char11

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
