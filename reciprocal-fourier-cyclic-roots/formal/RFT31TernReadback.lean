module

public import RFT31NineReaderDefinitions
public import RFT31TernStatement
public import RFT31NinthRows
import RFT31OrbitRecoding

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

open BoundaryFibre CyclicFibre NinthFibre RigidTrace

variable {ξ ω ζ : ℂ}

theorem reader_index (i : Fin 32) : key (Fin.castAdd 17 i) = ternary i := by
  have h : (Fin.castAdd 17 i).val < 32 := i.isLt
  unfold key
  rw [dite_eq_left h]; rfl

theorem ninth_above_third (hz : IsPrimitiveRoot ζ 3) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ 9 ∧ ξ ^ 3 = ζ := by
  obtain ⟨z, h⟩ : ∃ z : ℂ, IsPrimitiveRoot z 9 :=
    ⟨_, Complex.isPrimitiveRoot_exp 9 (by decide)⟩
  have hc : IsPrimitiveRoot (z ^ 3) 3 := IsPrimitiveRoot.pow (by decide : 0 < 9) h rfl
  obtain ⟨a, ha, hu, he⟩ := hc.isPrimitiveRoot_iff.mp hz
  have h9 : a.Coprime 9 := by
    have hv : ∀ i : Fin 3, i.val.Coprime 3 → i.val.Coprime 9 := by decide
    exact hv ⟨a, ha⟩ hu
  exact ⟨z ^ a, h.pow_of_coprime _ h9, (exchange z a 3).trans he⟩

theorem native_row (i : Fin 32) (b : Bool) (hξ : IsPrimitiveRoot ξ 9) :
    row (ternary i b) ξ = colorRow i b (ξ ^ 3) := by
  have he (j : Time) : ξ ^ (ternary i b j).val = (ξ ^ 3) ^ (orderThree i b j).val :=
    rescale hξ.pow_eq_one 3 (orderThree i b j)
  funext j
  rw [row, colorRow, ← he j, ← he 0, eq_div_iff (pow_ne_zero _ (hξ.ne_zero (by decide))),
    ← periodic_add hξ.pow_eq_one, sub_add_cancel]

theorem original_of_ninth (i : Fin 32) (b : Bool) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) (h : fixedRow (ternary i) b ξ ω) :
    fixedThird i b (ξ ^ 3) ω := by
  have hf : profile (forward ω) (backward ω) (row (ternary i (!b)) ξ) =
      energy (ternary i (!b)) ξ ω := funext (row_profile _ hξ hω)
  unfold fixedThird
  rw [← native_row i b hξ, ← native_row i (!b) hξ]
  dsimp only
  rw [hf]
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26
