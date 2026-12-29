module

public import RFT31RigidSigns
public import RFT31RigidLifts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem interior_label (i : Time) (h₀ : i ≠ 0) (h₁ : i ≠ 13) : i.val.Coprime 13 := by
  have h : ∀ j : Fin 26, j.val ≠ 0 → j.val ≠ 13 → j.val.Coprime 13 := by decide
  refine h ⟨i.val, i.val_lt⟩ ?_ ?_
  · change i.val ≠ 0
    intro he
    apply h₀
    rw [← ZMod.natCast_zmod_val i, he, Nat.cast_zero]
  · change i.val ≠ 13
    intro he
    apply h₁
    rw [← ZMod.natCast_zmod_val i, he]; rfl

theorem lift_half {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (t : ℕ) :
    (ω ^ powerIndex t) ^ 13 = -1 := by
  have he : powerIndex t % 2 = 1 := by
    rw [powerIndex, Nat.add_mod, Nat.mul_mod, show 144 % 2 = 0 by decide, zero_mul]; decide
  rw [exchange ω (powerIndex t) 13, half_root hω,
    ← periodic_power (show (-1 : ℂ) ^ 2 = 1 by norm_num), he, pow_one]

theorem lift_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 26) :
    ω ^ powerIndex 0 = -1 := by
  rw [← periodic_power hω.pow_eq_one]
  exact half_root hω

theorem vanish {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k h : Time)
    (hk : k.val.Coprime 13) (hh : h.val.Coprime 13) :
    (∑ t ∈ Finset.range 13, ((ω ^ powerIndex t) ^ k.val) ^ h.val) = 0 := by
  have hp : IsPrimitiveRoot (ω ^ 144) 13 :=
    hω.pow_div_gcd 144 (by decide)
  have hv := ((hp.pow_of_coprime _ hk).pow_of_coprime _ hh).geom_sum_eq_zero (by decide)
  have term (t : ℕ) :
      ((ω ^ powerIndex t) ^ k.val) ^ h.val =
      ((ω ^ 91) ^ k.val) ^ h.val * (((ω ^ 144) ^ k.val) ^ h.val) ^ t := by
    rw [powerIndex, pow_add, pow_mul, mul_pow, mul_pow, exchange (ω ^ 144) t k.val,
      exchange ((ω ^ 144) ^ k.val) t h.val]
  simp only [term]
  rw [← Finset.mul_sum, hv, mul_zero]

theorem lag_trace {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k h : Time)
    (hk : k.val.Coprime 13) :
    (∑ t ∈ Finset.range 13, ((ω ^ powerIndex t) ^ k.val) ^ h.val) =
      (if h = 0 then (13 : ℂ) else 0) +
      (if h = 13 then 13 * (-1 : ℂ) ^ k.val else 0) := by
  by_cases ha : h = 0
  · subst h
    simp [ZMod.val_zero, show (0 : Time) ≠ 13 by decide]
  by_cases hb : h = 13
  · subst h
    have hn := show (13 : Time) ≠ 0 by decide
    have e (t : ℕ) : ((ω ^ powerIndex t) ^ k.val) ^ 13 = (-1 : ℂ) ^ k.val := by
      rw [exchange (ω ^ powerIndex t) k.val 13, lift_half hω]
    simp [show (13 : Time).val = 13 from rfl, e, hn, nsmul_eq_mul]
  rw [vanish hω k h hk (interior_label h ha hb), ite_eq_right ha, ite_eq_right hb, add_zero]

theorem complete_trace {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (w : Word) (ξ : ℂ) (k : Time) (hk : k.val.Coprime 13) :
    (∑ t ∈ Finset.range 13, fromLags w ξ (ω ^ powerIndex t) k) =
      autocorrelation w ξ 0 * 13 + autocorrelation w ξ 13 * (13 * (-1 : ℂ) ^ k.val) := by
  unfold fromLags
  rw [Finset.sum_comm]
  have closed (h : Time) := lag_trace hω k h hk
  simp only [← Finset.mul_sum, closed]
  simp [mul_add, mul_ite, Finset.sum_add_distrib]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
