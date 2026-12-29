module

public import BHP3CenterSlots

public section

/- Full centralizer of the single literal letter. This does not
identify a centered subspace or compute a joint centralizer. -/
namespace BHP3Rect.Spectrum.Listed

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem dimension {v : Point → ℂ} (hi : Function.Injective v)
    (h : Display A (fun i : Pack => v (addressOf i))) :
    Module.finrank ℂ (commuting A) = 618 := by
  obtain ⟨E,D,he,hd,ha⟩ := h
  have m : commuting A ≃ₗ[ℂ] (EqualPairs → ℂ) :=
    (conjugate (B := tableOf v) he hd ha).trans (diagonalSpace hi)
  rw [m.finrank_eq, Module.finrank_fintype_fun_eq_card, equal_card]

theorem literal_dimension (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    Module.finrank ℂ
      (commuting (literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1)) = 618 := by
  obtain ⟨R,S,hR,hS,law,hi,_⟩ := separated ζ hζ
  exact dimension hi (actual_display hζ hR hS law)

end BHP3Rect.Spectrum.Listed
