module

public import RFT31LastCarrier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus

theorem prime_root {z : ℂ} {p : ℕ} (hp : Nat.Prime p) (h : z^p = 1) (hn : z ≠ 1) :
    IsPrimitiveRoot z p := by
  classical
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp _ hn
  exact (Polynomial.mem_nthRootsFinset hp.pos (1 : ℂ)).mpr h

theorem split_even {y v : ℂ} (hv : IsPrimitiveRoot v 4) (h : y^2 = 1) :
    y = 1 ∨ y = v^2 := by
  have h2 := hv.pow_of_dvd (by decide : 2 ≠ 0) (by decide)
  change IsPrimitiveRoot (v^2) 2 at h2
  obtain ⟨i,hi,he⟩ := h2.eq_pow_of_pow_eq_one h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [pow_zero] at he
    exact Or.inl he.symm
  · rw [pow_one] at he
    exact Or.inr he.symm

theorem primary_slots {y z : ℂ} (hy : y^4 = 1) (hz : z^5 = 1)
    (hc : y^2 = 1 ∨ z = 1) :
    ∃ (v w : ℂ) (r : Fin 5), IsPrimitiveRoot v 4 ∧ IsPrimitiveRoot w 5 ∧
      v ^ slot r = y ∧ w ^ component r = z := by
  obtain ⟨v,hv⟩ : ∃ v : ℂ, IsPrimitiveRoot v 4 :=
    ⟨_, Complex.isPrimitiveRoot_exp 4 (by decide)⟩
  obtain ⟨w,hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 5 :=
    ⟨_, Complex.isPrimitiveRoot_exp 5 (by decide)⟩
  by_cases he : y^2 = 1
  · rcases split_even hv he with h | h
    · by_cases hf : z = 1
      · exact ⟨v,w,0,hv,hw, (pow_zero v).trans h.symm, (pow_zero w).trans hf.symm⟩
      · exact ⟨v,z,3,hv,prime_root (by decide) hz hf, (pow_zero v).trans h.symm, pow_one z⟩
    · by_cases hf : z = 1
      · exact ⟨v,w,1,hv,hw,h.symm,(pow_zero w).trans hf.symm⟩
      · exact ⟨v,z,4,hv,prime_root (by decide) hz hf,h.symm,pow_one z⟩
  have hf := hc.resolve_left he
  have hx : IsPrimitiveRoot y 4 := by
    obtain ⟨i,hi,hh⟩ := hv.eq_pow_of_pow_eq_one hy
    rw [← hh] at he ⊢
    rw [← pow_mul, hv.pow_eq_one_iff_dvd] at he
    exact hv.pow_of_coprime i (by
      rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> decide)
  exact ⟨y,w,2,hx,hw,pow_one y,(pow_zero w).trans hf.symm⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
