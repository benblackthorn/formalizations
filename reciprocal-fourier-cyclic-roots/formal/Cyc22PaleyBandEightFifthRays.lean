module

public import Cyc22PaleyBandEightFifthSkewOriginal
public import Cyc22PaleyBandEightHighRays

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable {x y : F}

theorem paired_flip (x : F) : paired (-x) = paired x := by
  ext t
  rw [paired_criterion,paired_criterion,show (-x)^2=x^2 by ring]

theorem paired_rep (hx : x ≠ 0) : ∃ i : Fin 5, paired x = paired (fourRay i) := by
  obtain ⟨i,h|h⟩ := ray hx
  · exact ⟨i,by rw [h]⟩
  · exact ⟨i,by rw [h,paired_flip]⟩

theorem square_recovered (hx : x ≠ 0) (he : paired x = paired y) : x^2 = y^2 := by
  have ha : x ∈ paired y := by rw [← he,paired_mem]; exact .inl rfl
  have hb : y ∈ paired x := by rw [he,paired_mem]; exact .inl rfl
  rcases paired_criterion.mp ha with h|h
  · exact h
  rcases paired_criterion.mp hb with k|k
  · exact k.symm
  exfalso
  apply mul_ne_zero (show (80:F) ≠ 0 by decide) (pow_ne_zero 2 hx)
  linear_combination -h - 9*k

theorem paired_inj {i j : Fin 5} (he : paired (fourRay i) = paired (fourRay j)) :
    i = j := by
  have hv := square_recovered (four_ray_ne i) he
  have hp : (fourRay i-fourRay j)*(fourRay i- -fourRay j) = 0 := by
    linear_combination hv
  exact four_ray_inj i j (sub_eq_zero.mp
    ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr (four_ray_avoid i j))))

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
