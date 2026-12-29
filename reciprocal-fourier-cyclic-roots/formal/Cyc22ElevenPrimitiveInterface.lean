module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe

theorem primitive_wave {z : ℂ} (hz : IsPrimitiveRoot z 22) :
    IsPrimitiveRoot (z^12) 11 := by
  have h₂ : IsPrimitiveRoot (z^2) 11 :=
    hz.pow_of_dvd (by decide : 2 ≠ 0) (by decide)
  have hw := (h₂.pow_iff_coprime (by decide) 6).mpr (by decide)
  rw [← pow_mul] at hw
  exact hw

end Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe
