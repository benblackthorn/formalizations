module

public import RFT31OrientSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

variable {t : ℂ} {m i a : ℕ}

theorem conductorUnit (h : a%6 = 1) (h₅ : ¬5 ∣ a) (h₁₃ : ¬13 ∣ a) :
    a.Coprime 4680 := by
  have p₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ a by omega)).symm
  have p₃ := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ a by omega)).symm
  have p₅ := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h₅).symm
  have p₁₃ := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h₁₃).symm
  exact (((p₂.pow_right 3).mul_right (p₃.pow_right 2)).mul_right p₅).mul_right p₁₃

theorem adjustFive (ht : IsPrimitiveRoot t m) (hm : 0 < m)
    (hi : IsPrimitiveRoot (t^i) m) (h3 : 3 ∣ m → i%3 = 1) :
    ∃ b : ℕ, b%6 = 1 ∧ ¬5 ∣ b ∧ t^b = t^i := by
  obtain ⟨c,hc,he⟩ := adjustSix ht ((ht.pow_iff_coprime hm i).mp hi) h3
  by_cases h₅ : 5 ∣ c
  · have hu := (ht.pow_iff_coprime hm c).mp (by rw [he]; exact hi)
    have hs : ¬5 ∣ m := fun hd => noCommon hu (by decide : Nat.Prime 5) hd h₅
    exact ⟨c+6*m,by omega,by omega,(raisePeriod ht c 6).trans he⟩
  · exact ⟨c,hc,h₅,he⟩

theorem liftPower (ht : IsPrimitiveRoot t m) (hm : 0 < m)
    (hi : IsPrimitiveRoot (t^i) m) (h3 : 3 ∣ m → i%3 = 1) :
    ∃ a : ℕ, a.Coprime 4680 ∧ a%6 = 1 ∧ t^a = t^i := by
  obtain ⟨b,hb,h₅,he⟩ := adjustFive ht hm hi h3
  by_cases h₁₃ : 13 ∣ b
  · have hu := (ht.pow_iff_coprime hm b).mp (by rw [he]; exact hi)
    have hs : ¬13 ∣ m := fun hd => noCommon hu (by decide : Nat.Prime 13) hd h₁₃
    exact ⟨b+30*m,conductorUnit (by omega) (by omega) (by omega),by omega,
      (raisePeriod ht b 30).trans he⟩
  · exact ⟨b,conductorUnit hb h₅ h₁₃,hb,he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
