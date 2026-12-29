module

public import RFT31P17Template

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

theorem time_cases {P : Time → Prop} (h : ∀ i : Fin 26, P i.val) (j : Time) : P j := by
  simpa only [ZMod.natCast_zmod_val] using h ⟨j.val, j.val_lt⟩

theorem color_pair (b : Bool) (j : Time) : color b j = digit j := by
  cases b
  · rfl
  · refine time_cases (P := fun k => color true k = digit k) ?_ j
    intro i
    fin_cases i <;> rfl

theorem height_pair (b : Bool) (j : Time) :
    height b j = if raised j then (if b then -1 else 1) else 0 := by
  refine time_cases (P := fun k =>
    height b k = if raised k then (if b then -1 else 1) else 0) ?_ j
  intro i
  cases b <;> fin_cases i <;> rfl

theorem opposite (j : Time) : digit (j + 13) = 2 * digit j % 3 := by
  refine time_cases (P := fun k => digit (k + 13) = 2 * digit k % 3) ?_ j
  intro i
  fin_cases i <;> rfl

theorem repeated (j : Time) : raised (j + 13) = raised j := by
  refine time_cases (P := fun k => raised (k + 13) = raised k) ?_ j
  intro i
  fin_cases i <;> rfl

/-- Use the parameter on the first strand and its inverse on the second. -/
noncomputable abbrev parameter (b : Bool) (t : ℂ) := if b then t⁻¹ else t

theorem letter_eq (b : Bool) (ξ t : ℂ) (j : Time) :
    letter b ξ t j = sample ξ (parameter b t) j := by
  rw [letter, color_pair, height_pair]
  cases b <;> cases h : raised j <;> simp [h, parameter, sample, bit]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
