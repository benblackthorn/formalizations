module

public import ConductorDescent.SmallNorm.MixedTen
public import ConductorDescent.SmallNorm.LongTen
public import ConductorDescent.SmallNorm.WaveDescent

/-!
# The next prime when the alphabet omits seven, eleven and thirteen
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

variable {k : ℕ}

theorem gap_of_absent (ho : Odd k) (least : 3 = k.minFac)
    (seven : ¬7 ∣ k) (eleven : ¬11 ∣ k) (thirteen : ¬13 ∣ k) : Gap k := by
  intro r rp rd
  have low := Nat.minFac_le_of_dvd rp.two_le rd
  obtain ⟨i, hi⟩ := ho.of_dvd_nat rd
  have miss : r ≠ 7 := fun h => seven (h ▸ rd)
  have miss' : r ≠ 11 := fun h => eleven (h ▸ rd)
  have miss'' : r ≠ 13 := fun h => thirteen (h ▸ rd)
  have nine : r ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ rp)
  have fifteen : r ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ rp)
  omega

end ConductorDescent.SmallNorm.Time.Ten
