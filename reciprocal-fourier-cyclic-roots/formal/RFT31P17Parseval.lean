module

public import RFT31P17Spectrum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

theorem time_sum {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (h : Time) :
    (∑ k : Time, (ω ^ k.val) ^ h.val) = if h = 0 then 26 else 0 := by
  by_cases he : h = 0
  · subst h
    simp [ZMod.card]
  rw [ite_eq_right he]
  have hn : ω ^ h.val ≠ 1 := by
    intro hv
    have hd := Nat.eq_zero_of_dvd_of_lt (hω.dvd_of_pow_eq_one _ hv) h.val_lt
    apply he
    rw [← ZMod.natCast_zmod_val h, hd, Nat.cast_zero]
  let f (k : Time) := (ω ^ k.val) ^ h.val
  have ht : (∑ k, f k) = (∑ k, f k) * ω ^ h.val := by
    calc
      _ = ∑ k : Time, f (k + 1) := by
        symm
        exact Fintype.sum_equiv (Equiv.addRight (1 : Time)) _ _ (fun _ => rfl)
      _ = _ := by
        simp only [f, RigidTrace.periodic_add hω.pow_eq_one, show (1 : Time).val = 1 from rfl,
          pow_one, mul_pow, Finset.sum_mul]
  have hz : (∑ k, f k) * (ω ^ h.val - 1) = 0 := by
    rw [mul_sub, mul_one, ← ht, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
