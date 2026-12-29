module

public import Cyc22PaleyFiveAlternants

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable (x y z a b c : F)

theorem five_v_ne {i j k : F} (h : ReverseAxes i j k) : fiveV i j k ≠ 0 := by
  simp only [fiveV,ne_eq,mul_eq_zero,sub_eq_zero,not_or]
  exact ⟨⟨⟨⟨⟨h.nz₁,h.nz₂⟩,h.nz₃⟩,h.ab.symm⟩,h.ac.symm⟩,h.bc.symm⟩

theorem five_seven_zero : altPatch (fun t => t^7) 0 x y z a b c =
    105 * (fiveV x y z * (x+y+z)) * (fiveV a b c * (a+b+c)) := by
  change fiveMix (cubePatch (fun t => t^7) 0) x y z a b c = _
  rw [five_cube_seven]
  simp only [five_mix_add,five_mix_scale,five_mix_sym,five_alt_rep,five_124]
  ring

theorem five_eight_zero : altPatch (fun t => t^8) 0 x y z a b c =
    fiveV x y z * fiveV a b c *
      (168 * fiveH x y z * fiveH a b c + 280 * threeE x y z * threeE a b c) := by
  change fiveMix (cubePatch (fun t => t^8) 0) x y z a b c = _
  rw [five_cube_eight]
  simp only [five_mix_add,five_mix_scale,five_mix_sym,five_alt_rep,five_125,five_134]
  ring

theorem five_at_six (s : F) : altPatch (fun t => t^6) s x y z a b c =
    fiveV a b c * (60 * fiveV x y z) := by
  rw [alt_shift_six,alt_six]
  unfold fiveV
  ring

theorem five_at_seven (s : F) : altPatch (fun t => t^7) s x y z a b c =
    fiveV a b c * ((420*s + 105*(x+y+z)*(a+b+c)) * fiveV x y z) := by
  rw [alt_shift_seven,five_at_six,five_seven_zero]
  ring

theorem five_at_eight (s : F) : altPatch (fun t => t^8) s x y z a b c =
    fiveV a b c * ((1680*s^2 + 840*s*(x+y+z)*(a+b+c) +
      168*fiveH x y z*fiveH a b c + 280*threeE x y z*threeE a b c) * fiveV x y z) := by
  rw [alt_shift_eight,five_at_six,five_seven_zero,five_eight_zero]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
