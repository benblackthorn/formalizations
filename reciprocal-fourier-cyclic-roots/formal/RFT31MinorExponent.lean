module

public import RFT31MinorAdjugate
public import RFT31MinorBound
public import RFT31MinorSelect

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

/-- Choose the minor once. Its absolute determinant works on *every* label. -/
theorem common_exponent (hs : separates R) (hm : ∀ i, mixed (R i))
    (y : Fin m → ℂˣ) (hy : ∀ i, monomial y (R i) = 1) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ m ∧ ∀ k, y k ^ r = 1 := by
  obtain ⟨A, ha, hrows⟩ := genuine_minor hs
  have hdir (k : Fin m) : mixed (A k) := by
    obtain ⟨i, hi⟩ := hrows k
    rw [hi]
    exact hm i
  have hunit (k : Fin m) : monomial y (A k) = 1 := by
    obtain ⟨i, hi⟩ := hrows k
    rw [hi]
    exact hy i
  have hsize : A.det.natAbs ≤ 2 ^ m := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
    exact mixed_bound A hdir
  have hpos : 0 < A.det.natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Nat.cast_zero]
    exact abs_pos.mpr ha
  exact ⟨A.det.natAbs, hpos, hsize, mono_absolute y A hunit⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
