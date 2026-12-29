module

public import RFT31CubeUnique
public import RFT31CubeProjection
public import RFT31CubeResidue

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

theorem bill_sum (hu : IsPrimitiveRoot ρ (3 ^ (s+1))) {n : ℤ} (e f : Packet s)
    (h : fee e + fee f = (n : ℂ)) :
    bill (third_root hu) e + bill (third_root hu) f = n := by
  apply (Int.cast_injective (α := ℂ))
  rw [Int.cast_add, bill_cast, bill_cast]
  exact h

/-- Applies to arbitrary elements, including the two integral half-sums. -/
theorem one : oneMass := by
  intro s ρ x y hρ hx hy h
  obtain ⟨e, f, rfl, rfl, hh⟩ :=
    presentation hρ hx hy (n := 1) (by rw [Int.cast_one]; exact h)
  by_contra! hn
  have hb := bill_sum hρ e f hh
  have he := positive_bill (third_root hρ) e hn.1
  have hf := positive_bill (third_root hρ) f hn.2
  omega

/-- No nonvanishing or positivity assumption on either element. -/
theorem two : twoMass := by
  intro s ρ x y hρ hx hy h
  have nx := nonzero_left hρ hy h
  have ny := nonzero_left hρ hx (x := y) (by rw [add_comm]; exact h)
  obtain ⟨e, f, rfl, rfl, hh⟩ :=
    presentation hρ hx hy (n := 2) (by norm_num; exact h)
  have hb := bill_sum hρ e f hh
  have he := positive_bill (third_root hρ) e nx
  have hf := positive_bill (third_root hρ) f ny
  obtain ⟨mx, sx⟩ := unit_bill (third_root hρ) e nx (by omega)
  obtain ⟨my, sy⟩ := unit_bill (third_root hρ) f ny (by omega)
  exact ⟨mx, my, sx, sy⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
