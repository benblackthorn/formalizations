module

public import RFT31OrientStatement
public import Mathlib.Data.Nat.Prime.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

variable {t : ℂ} {m i : ℕ}

theorem noCommon (hi : i.Coprime m) {p : ℕ} (hp : p.Prime) (hm : p ∣ m) :
    ¬ p ∣ i := by
  intro hd
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hm⟩) hi

theorem raisePeriod (ht : IsPrimitiveRoot t m) (i j : ℕ) :
    t ^ (i+j*m) = t^i := by
  rw [pow_add, Nat.mul_comm j m, pow_mul, ht.pow_eq_one, one_pow, mul_one]

theorem adjustTwo (ht : IsPrimitiveRoot t m)
    (hi : i.Coprime m) (h3 : 3 ∣ m → i%3 = 1) :
    ∃ b : ℕ, b%2 = 1 ∧ (3 ∣ m → b%3 = 1) ∧ t^b = t^i := by
  by_cases he : i%2 = 1
  · exact ⟨i,he,h3,rfl⟩
  have ho : ¬2 ∣ m := fun hm => noCommon hi Nat.prime_two hm (by omega)
  exact ⟨i+1*m,by omega,by omega,raisePeriod ht i 1⟩

theorem adjustSix (ht : IsPrimitiveRoot t m)
    (hi : i.Coprime m) (h3 : 3 ∣ m → i%3 = 1) :
    ∃ b : ℕ, b%6 = 1 ∧ t^b = t^i := by
  obtain ⟨b,hb,hc,hp⟩ := adjustTwo ht hi h3
  have he : b%6 = 1 ∨ (b+2*m)%6 = 1 ∨ (b+4*m)%6 = 1 := by
    have hm : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
    have h : b%6 = 1 ∨ b%6 = 3 ∨ b%6 = 5 := by omega
    rcases hm with h₁|h₁|h₁ <;> rcases h with h₂|h₂|h₂ <;> omega
  rcases he with h|h|h
  · exact ⟨b,h,hp⟩
  · exact ⟨_,h,(raisePeriod ht b 2).trans hp⟩
  · exact ⟨_,h,(raisePeriod ht b 4).trans hp⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
