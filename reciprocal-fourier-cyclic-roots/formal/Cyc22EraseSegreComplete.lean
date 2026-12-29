module

public import Cyc22EraseSegreWindow

public section

/- Construct the boundary of the special algebra of the actual
   saturated family. The nonempty index supplies a phantom tag for
   auxiliary gauges, not a proposed label for the observed point. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {m : SegreFamily q R} {coeff : G × G → ℂ}

theorem some_entry (section_one : reference m.zeroSlots coeff = 1)
    (p : Fibre m.s →ₐ[ℂ] ℂ) : ∃ L I, p (m.zeroSlots L I) ≠ 0 := by
  by_contra none
  have kill (L I : G) : p (m.zeroSlots L I) = 0 := by
    by_contra nz
    exact none ⟨L,I,nz⟩
  have e := congrArg p section_one
  simp only [reference,map_sum,map_mul,kill,mul_zero,Finset.sum_const_zero,map_one] at e
  exact zero_ne_one e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
end
