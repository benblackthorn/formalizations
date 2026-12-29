module

public import RFT31HalfExpel
public import RFT31HalfThirty
public import RFT31SlotProfile

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

theorem power_orders (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (hm : 0 < m) (ht : IsPrimitiveRoot t m) (hS : S.Nonempty) (hU : S ≠ Finset.univ)
    (hs : subtotal S (word i b) u ω t = 26*(r : ℂ)) :
    m ∣ 156 ∨ m ∣ 390 := by
  have h : (t^78)^m = 1 := by rw [pow_flip, ht.pow_eq_one, one_pow]
  obtain ⟨q, hq, hv⟩ := IsPrimitiveRoot.exists_pos h hm.ne'
  rcases small_order hu hw (ht.ne_zero hm.ne') hq hv i b hS hU hs with h | h
  · have he := (hv.pow_eq_one_iff_dvd _).mpr h
    rw [← pow_mul] at he
    exact Or.inl (ht.dvd_of_pow_eq_one _ he)
  · have he := (hv.pow_eq_one_iff_dvd _).mpr h
    rw [← pow_mul] at he
    exact Or.inr (ht.dvd_of_pow_eq_one _ he)

theorem restrict_orders : residual29 := by
  intro i b u ω t m hu hw hm ht S r he
  obtain ⟨hS, hU, _, _, hs⟩ := he
  rw [as_lags hw] at hs
  have hh := power_orders (i := i) (b := b) (r := r) hu hw hm ht hS hU hs
  by_cases h : 13 ∣ m
  · exact Or.inr ⟨h, hh⟩
  have hc := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h).symm
  left
  rcases hh with h156 | h390
  · exact hc.dvd_of_dvd_mul_left (show m ∣ 13*12 from h156)
  · have h30 := hc.dvd_of_dvd_mul_left (show m ∣ 13*30 from h390)
    have ht' := (ht.pow_eq_one_iff_dvd 30).mpr h30
    have h6 := thirty (i := i) (b := b) (r := r) hu hw ht' hS hU hs
    exact dvd_trans (ht.dvd_of_pow_eq_one _ h6) (by decide)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
