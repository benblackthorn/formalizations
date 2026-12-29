module

public import RFT31RigidFourier
public import RFT31RigidTransfer

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

/-- t=0 is useful in the orthogonality sum but is not an automorphism. -/
abbrev powerIndex (t : ℕ) : ℕ := 91 + 144 * t

theorem lift_unit {t : ℕ} (ht : t < 13) (hne : t ≠ 0) :
    (powerIndex t).Coprime 234 ∧ powerIndex t % 9 = 1 ∧
    powerIndex t % 2 = 1 ∧ powerIndex t % 13 = t := by
  have all : ∀ i : Fin 13, i.val ≠ 0 →
      (powerIndex i.val).Coprime 234 ∧ powerIndex i.val % 9 = 1 ∧
      powerIndex i.val % 2 = 1 ∧ powerIndex i.val % 13 = i.val := by decide
  exact all ⟨t, ht⟩ hne

theorem combined {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26) :
    (ξ * ω) ^ 234 = 1 ∧ (ξ * ω) ^ 208 = ξ ∧ (ξ * ω) ^ 27 = ω := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, ← periodic_power hξ.pow_eq_one 234, ← periodic_power hω.pow_eq_one 234]
    change ξ ^ 0 * ω ^ 0 = 1
    rw [pow_zero, pow_zero, one_mul]
  · rw [mul_pow, ← periodic_power hξ.pow_eq_one 208, ← periodic_power hω.pow_eq_one 208]
    change ξ ^ 1 * ω ^ 0 = ξ
    rw [pow_one, pow_zero, mul_one]
  · rw [mul_pow, ← periodic_power hξ.pow_eq_one 27, ← periodic_power hω.pow_eq_one 27]
    change ξ ^ 0 * ω ^ 1 = ω
    rw [pow_zero, pow_one, one_mul]

theorem same_row {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    {m : ℕ} (hm : m % 9 = 1) :
    Carries (ξ * ω) ((ξ * ω) ^ m) ξ ξ ∧
    Carries (ξ * ω) ((ξ * ω) ^ m) ω (ω ^ m) := by
  let x := ξ * ω
  have he : ξ ^ m = ξ := by rw [← periodic_power hξ.pow_eq_one, hm, pow_one]
  have recover (r : ℕ) : Carries x (x ^ m) (x ^ r) ((x ^ r) ^ m) := by
    rw [exchange x r m]
    exact (Carries.generator x (x ^ m)).pow r
  have a := recover 208
  have b := recover 27
  have ea : x ^ 208 = ξ := (combined hξ hω).2.1
  have eb : x ^ 27 = ω := (combined hξ hω).2.2
  rw [ea, he] at a
  rw [eb] at b
  exact ⟨a, b⟩

theorem transfer_sum {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (w : Word) (S : Finset Time) (q : ℚ)
    (hq : ∑ k ∈ S, fromLags w ξ ω k = (q : ℂ))
    {t : ℕ} (ht : t < 13) (hne : t ≠ 0) :
    ∑ k ∈ S, fromLags w ξ (ω ^ powerIndex t) k = (q : ℂ) := by
  obtain ⟨hcop, hmod, _⟩ := lift_unit ht hne
  obtain ⟨hrow, htime⟩ := same_row hξ hω hmod
  refine Carries.rational (by decide : 0 < 234) (combined hξ hω).1 hcop ?_ q hq
  refine Carries.sum S ?_
  intro k
  unfold fromLags
  refine Carries.sum Finset.univ ?_
  intro h
  refine Carries.mul ?_ ((htime.pow k.val).pow h.val)
  unfold autocorrelation
  exact Carries.sum Finset.univ fun j => hrow.pow (w (j + h) - w j).val

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
