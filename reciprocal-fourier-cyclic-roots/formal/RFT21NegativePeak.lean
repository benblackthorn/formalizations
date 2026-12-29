module

public import RFT21NegativePair
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

/- Directly use the stated positive off-peak shift g+h. The second
   character is evaluated at -g and the second slot is 1/x_g. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

private def rightShift (g : G) : G ≃ G where
  toFun h := h + g
  invFun u := u - g
  left_inv h := by simp
  right_inv u := by simp

omit [DecidableEq G] in
theorem character_total (χ : AddChar G ℂ) :
    (∑ h : G, χ h) = if χ = 0 then (Fintype.card G : ℂ) else 0 := by
  by_cases hz : χ = 0
  · subst χ
    simp [AddChar.zero_apply]
  · rw [ite_eq_right hz]
    by_contra ne
    apply hz
    apply AddChar.ext
    intro g
    rw [AddChar.zero_apply]
    apply mul_right_cancel₀ ne
    rw [one_mul,Finset.mul_sum]
    apply Fintype.sum_equiv (rightShift G g)
    intro h
    change χ g * χ h = χ (h + g)
    rw [add_comm,χ.map_add_eq_mul]

omit [DecidableEq G] in
theorem profile_shift (x : G → ℂ) (χ : AddChar G ℂ) :
    profile (forward G) (backward G) x χ =
      ∑ h : G, χ h * (∑ g : G, x (g+h) / x g) := by
  change (∑ i : G, χ i * x i) * (∑ g : G, χ (-g) * (x g)⁻¹) = _
  rw [Finset.mul_sum]
  calc
    _ = ∑ g : G, ∑ h : G, χ h * (x (g+h) / x g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_mul]
      symm
      apply Fintype.sum_equiv (rightShift G g)
      intro h
      change χ h * (x (g+h) / x g) = (χ (h+g) * x (h+g)) * (χ (-g) * (x g)⁻¹)
      have z : χ (h+g) * χ (-g) = χ h := by
        rw [← χ.map_add_eq_mul,add_assoc,add_neg_cancel,add_zero]
      rw [div_eq_mul_inv,add_comm g h]
      calc
        _ = (χ (h+g) * χ (-g)) * (x (h+g) * (x g)⁻¹) := by rw [z]
        _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]

theorem ideal_profile (x : G → ℂ) (hn : ∀ g, x g ≠ 0)
    (off : idealOffPeak G x) (χ : AddChar G ℂ) :
    profile (forward G) (backward G) x χ = idealPowers G χ := by
  have shape (h : G) : (∑ g : G, x (g+h) / x g) =
      (if h = 0 then (Fintype.card G : ℂ) + 1 else 0) - 1 := by
    by_cases e : h = 0
    · subst h
      have diag (g : G) : x (g+0) / x g = 1 := by rw [add_zero,div_self (hn g)]
      rw [ite_eq_left rfl]
      simp only [diag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      ring
    · rw [ite_eq_right e,zero_sub]
      exact off h e
  rw [profile_shift]
  simp only [shape,mul_sub,mul_one,Finset.sum_sub_distrib]
  have spike : (∑ h : G, χ h * (if h = 0 then (Fintype.card G : ℂ) + 1 else 0)) =
      (Fintype.card G : ℂ) + 1 := by simp [mul_ite]
  rw [spike,character_total]
  by_cases e : χ = 0 <;> simp [idealPowers,e]

theorem normalized (x : G → ℂ) (hn : ∀ g, x g ≠ 0)
    (off : idealOffPeak G x) :
    (fun g => x g / x 0) ∈ fibre (forward G) (backward G) (negativePowers G 1) 0 := by
  let y := fun g => x g / x 0
  have yn (g : G) : y g ≠ 0 := div_ne_zero (hn g) (hn 0)
  have yo : idealOffPeak G y := by
    intro h hh
    refine Eq.trans ?_ (off h hh)
    apply Finset.sum_congr rfl
    intro g _
    have cancel : x (g+h) / x g * x g = x (g+h) := by
      rw [div_eq_mul_inv,mul_assoc,inv_mul_cancel₀ (hn g),mul_one]
    apply (div_eq_iff (yn g)).mpr
    change x (g+h) / x 0 = x (g+h) / x g * (x g / x 0)
    rw [← mul_div_assoc,cancel]
  have same : negativePowers G 1 = idealPowers G := by
    funext χ
    by_cases hz : χ = 0 <;> simp [idealPowers,negativePowers,hz]
  rw [same]
  exact ⟨div_self (hn 0),yn,ideal_profile G y yn yo⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
