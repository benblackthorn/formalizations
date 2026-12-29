module

public import RFT31OrientLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

variable {t : ℂ} {m : ℕ}

theorem orientPower (ht : IsPrimitiveRoot t m) (hm : 0 < m) :
    ∃ a : ℕ, a.Coprime 4680 ∧ a%6 = 1 ∧ signedChoice m (t^a) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hp : IsPrimitiveRoot (point m) m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨i,hi,he⟩ := ht.eq_pow_of_pow_eq_one hp.pow_eq_one
  have hi' : IsPrimitiveRoot (t^i) m := by rw [he]; exact hp
  by_cases h3 : 3 ∣ m → i%3 = 1
  · obtain ⟨a,hu,hc,ha⟩ := liftPower ht hm hi' h3
    exact ⟨a,hu,hc,.inl (ha.trans he)⟩
  obtain ⟨hd,hn⟩ := not_imp.mp h3
  have hu := (ht.pow_iff_coprime hm i).mp hi'
  have hs := noCommon hu Nat.prime_three hd
  have hj : t^(m-i) = (point m)⁻¹ := by
    calc
      _ = t^(m-i) * (point m * (point m)⁻¹) := by
        rw [mul_inv_cancel₀ (hp.ne_zero hm.ne'), mul_one]
      _ = _ := by
        rw [← mul_assoc, ← he, ← pow_add, Nat.sub_add_cancel hi.le,
          ht.pow_eq_one, one_mul]
  have hj' : IsPrimitiveRoot (t^(m-i)) m := by rw [hj]; exact hp.inv
  obtain ⟨a,ha,hc,he'⟩ := liftPower ht hm hj' (by omega)
  exact ⟨a,ha,hc,.inr ⟨hd,he'.trans hj⟩⟩

theorem orderInList (hw : window t) (he : t^12 ≠ 1) :
    inList (orderOf t) := by
  have hp := IsPrimitiveRoot.orderOf t
  refine ⟨?_,fun hd => he ((hp.pow_eq_one_iff_dvd _).mpr hd)⟩
  rcases hw with h|h|h
  · exact .inl (hp.dvd_of_pow_eq_one _ h)
  · exact .inr (.inl (hp.dvd_of_pow_eq_one _ h))
  · exact .inr (.inr (hp.dvd_of_pow_eq_one _ h))

theorem candidateOrder (hm : inList m) (ht : signedChoice m t) :
    IsOfFinOrder t ∧ t^12 ≠ 1 := by
  have hn : m ≠ 0 := by
    intro h
    rw [h] at hm
    exact (by decide : ¬(0 ∣ 234 ∨ 0 ∣ 312 ∨ 0 ∣ 390)) hm.1
  have hp : IsPrimitiveRoot (point m) m := Complex.isPrimitiveRoot_exp m hn
  have hz : IsPrimitiveRoot t m := by
    rcases ht with rfl|⟨_,rfl⟩
    · exact hp
    · exact hp.inv
  exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨m,Nat.pos_of_ne_zero hn,hz.pow_eq_one⟩,
    fun h => hm.2 (hz.dvd_of_pow_eq_one _ h)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
