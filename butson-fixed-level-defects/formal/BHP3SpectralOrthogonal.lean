module

public import BHP3GaussScalar


public section

/- Translation by a vector where the pairings differ by one forces the
   character sum to vanish. The argument does not require choosing a root. -/
namespace BHP3Rect.Spectrum

variable {K : Type*} [CommRing K] [IsDomain K] {χ : Phase K} {d : K}

private theorem separates {x y : Plane} (h : x ≠ y) :
    ∃ a, pairing x a - pairing y a = 1 := by
  have unit : ∀ t : F, t ≠ 0 → ∃ w, t*w = 1 := by decide
  by_cases h₁ : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := fun e => h (Prod.ext h₁ e)
    obtain ⟨w,hw⟩ := unit _ (sub_ne_zero.mpr h₂)
    refine ⟨(0,w),?_⟩
    simp only [pairing,mul_zero,zero_add,← sub_mul,hw]
  · obtain ⟨w,hw⟩ := unit _ (sub_ne_zero.mpr h₁)
    refine ⟨(w,0),?_⟩
    simp only [pairing,mul_zero,add_zero,← sub_mul,hw]

/-- Translation of the plane used to reindex a character sum. -/
private def place (a : Plane) : Plane ≃ Plane where
  toFun z := z+a
  invFun z := z-a
  left_inv z := add_sub_cancel_right z a
  right_inv z := sub_add_cancel z a

theorem plane_pair (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) (x y : Plane) :
    (2*d)^2 * (∑ z : Plane, χ.val (pairing x z) * χ.val (-pairing y z)) =
      if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    have he (z : Plane) : χ.val (pairing x z) * χ.val (-pairing x z) = 1 := by
      rw [← χ.add, add_neg_cancel, χ.zero]
    rw [ite_eq_left rfl]
    simp only [he, Finset.sum_const, Finset.card_univ,
      show Fintype.card Plane = 25 by decide, nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (10*d + 1) * hd
  · rw [ite_eq_right h]
    obtain ⟨a,ha⟩ := separates h
    let f (z : Plane) := χ.val (pairing x z) * χ.val (-pairing y z)
    have hs (z : Plane) : f (place a z) = f z * χ.val 1 := by
      have hp : pairing x (z+a) + -pairing y (z+a) =
          pairing x z + -pairing y z + 1 := by
        rw [← ha]
        change pairing x (z.1+a.1,z.2+a.2) + -pairing y (z.1+a.1,z.2+a.2) = _
        unfold pairing
        ring1
      change f (z+a) = _
      unfold f
      rw [← χ.add, hp, χ.add, χ.add]
    have he := Equiv.sum_comp (place a) f
    simp only [hs, ← Finset.sum_mul] at he
    have hz : (∑ z, f z) * (χ.val 1 - 1) = 0 := by
      rw [mul_sub, mul_one, he, sub_self]
    change (2*d)^2 * (∑ z, f z) = 0
    rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn), mul_zero]

/-- A bit block and a plane frequency index one Fourier coordinate. -/
abbrev Pack := Bits × Plane

theorem sheet_pair (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) (A B : Bits) (x y : Plane) :
    (∑ z : Pack,
      (if z.1 = A then (2*d)^2 * χ.val (pairing x z.2) else 0) *
      (if z.1 = B then χ.val (-pairing y z.2) else 0)) =
      if (A,x) = (B,y) then 1 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single A]
  · by_cases h : A = B
    · subst B
      simpa [mul_assoc, Finset.mul_sum] using plane_pair hn hd x y
    · simp [h]
  · intro C _ h
    simp [h]
  · simp

end BHP3Rect.Spectrum
