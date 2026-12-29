module

public import RFT31CubeDiagonal
public import RFT31CubeRepresentation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- The integer right side is entered with sign minus once, and has
cube class exactly 1. No off-diagonal class survives this projection. -/
theorem project : normProjection := by
  intro s e f n h
  let g := add (add (square e) (square f)) (scalar s (-n))
  have hg : value g = 0 := by
    dsimp only [g]
    rw [value_add, value_add, value_scalar, Int.cast_neg,
      value_square, value_square, h, add_neg_cancel]
  have hs := zero_sectors g hg 1
  dsimp only [g] at hs
  rw [sector_add, sector_add, unit_sector, unit_sector, sector_scalar, ite_eq_left rfl,
    Int.cast_neg] at hs
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hs)

theorem presentation (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hx : x ∈ palette ρ) (hy : y ∈ palette ρ) {n : ℤ}
    (h : mass x + mass y = (n : ℂ)) :
    ∃ e f : Packet s, value e = x ∧ value f = y ∧ fee e + fee f = (n : ℂ) := by
  obtain ⟨e, he⟩ := represent hρ hx
  obtain ⟨f, hf⟩ := represent hρ hy
  exact ⟨e, f, he, hf, project s e f n (by rw [he, hf, h])⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
