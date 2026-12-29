module

public import Cyc22PaleyBandSevenSinglePanel
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Parity frame code used to index the single-site factorizations. -/
abbrev Index := Parity.Code

/-- Kind of panel recovered from the parity frame code. -/
@[expose] def frameType : Index → Parity.Kind
  | (_,.inl (b,_)) => Parity.symKind b
  | (_,.inr (b,_)) => Parity.skewKind b

/-- Nonzero dilation determined by the parity frame code. -/
@[expose] def stepAt : Index → F
  | (_,.inl (_,i)) => fourRay i
  | (_,.inr (_,i)) => SixField.step i

theorem stepAt_ne (i : Index) : stepAt i ≠ 0 := by
  rcases i with ⟨k,⟨b,i⟩|⟨b,i⟩⟩
  · exact four_ray_ne i
  · exact SixField.step_ne i

/-- Four omitted points of the indexed panel. -/
@[expose] def holes (i : Index) := (panel (frameType i)).points

/-- Return from panel coordinates by applying the step and origin. -/
@[expose] def putBack (i : Index) (x : F) := i.1 + stepAt i*x

theorem index_image (i : Index) :
    Parity.code i = (holes i).image (putBack i) := by
  rcases i with ⟨k,⟨b,i⟩|⟨b,i⟩⟩
  · exact panel_image (Parity.symKind b) k (fourRay i) (four_ray_ne i)
  · exact panel_image (Parity.skewKind b) k (SixField.step i) (SixField.step_ne i)

theorem index_of_four {H : Keys} (hh : H.card = 4) :
    ∃! i : Index, H = Parity.code i := by
  have he : H ∈ (Finset.univ : Keys).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hh⟩
  rw [← Parity.exact_cover] at he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  exact ⟨i,hi.symm,fun j hj => Parity.code_inj (hj.symm.trans hi.symm)⟩

theorem putBack_inj (i : Index) : Function.Injective (putBack i) :=
  Parity.affine_inj (stepAt_ne i) i.1

theorem frequency_inj (i : Index) : Function.Injective (fun x => stepAt i*x) :=
  fun _ _ h => mul_left_cancel₀ (stepAt_ne i) h

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
