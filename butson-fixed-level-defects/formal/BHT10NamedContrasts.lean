module

public import BHT10NamedInputs
import BHT10InversionContrast
import BHT10SignedAnchor
import BHT10PrimeMark

public section

noncomputable section
namespace BHT10Inversion.Examples
open Butson.OrderedFive.Display (board)
open BHT10.OrderTen.FiveCycle (signedH first_rational)
open scoped ComplexConjugate

private theorem signed_entries : reference = signedH (root 5) := by
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,b⟩
  cases s <;> cases t <;> rfl

theorem signed_second : (atOrigin reference).2 = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  change (Ten.pairAt reference (false,0)).2 = 0
  rw [signed_entries, Ten.comparison_at]
  exact first_rational (BHT10.Fourier.primitive 5)

theorem contrasts : separated := by
  have hi : atOrigin (seed 5) = (10,5) := Ten.inversion
  have hb : atOrigin board = (0,0) := Ten.section_five
  constructor
  · intro e
    have bad : (5 : ℕ) = 0 :=
      (congrArg Prod.snd (hi.symm.trans e)).trans signed_second
    exact (by decide : (5 : ℕ) ≠ 0) bad
  · rw [hi, hb]
    decide

theorem numbered : numerical ∧ separated :=
  ⟨comparison, contrasts⟩

end BHT10Inversion.Examples
end
