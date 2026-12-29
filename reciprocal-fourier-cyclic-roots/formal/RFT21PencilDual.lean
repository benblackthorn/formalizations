module

public import RFT21NegativeBilinear

public section

/- The two order-N transforms use the original positive and negative
   characters. Cancelling N uses its scalar inverse, not an integral
   domain or reducedness of the receiving algebra. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem opposite (χ ψ : AddChar G ℂ) :
    (∑ g : G, χ g * ψ (-g)) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have inv (g : G) : ψ g * ψ (-g) = 1 := by
    rw [← ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one]
  by_cases h : χ = ψ
  · subst χ
    simp only [inv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,ite_true]
  rw [ite_eq_right h]
  have miss : ∃ t : G, χ t ≠ ψ t := by
    by_contra none
    apply h
    ext t
    exact Classical.byContradiction fun e => none ⟨t,e⟩
  obtain ⟨t,ht⟩ := miss
  have notOne : χ t * ψ (-t) ≠ 1 := by
    intro e
    apply ht
    calc
      χ t = (χ t * ψ (-t)) * ψ t := by
        rw [mul_assoc,mul_comm (ψ (-t)),inv,mul_one]
      _ = ψ t := by rw [e,one_mul]
  let e : G ≃ G := ⟨fun g => g+t,fun g => g-t,
    fun g => add_sub_cancel_right g t,fun g => sub_add_cancel g t⟩
  have perm : χ t * ψ (-t) * (∑ g : G, χ g * ψ (-g)) = ∑ g : G, χ g * ψ (-g) := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv e
    intro g
    change χ t * ψ (-t) * (χ g * ψ (-g)) = χ (g+t) * ψ (-(g+t))
    rw [neg_add,χ.map_add_eq_mul,ψ.map_add_eq_mul]
    ring
  have z : (χ t * ψ (-t) - 1) * (∑ g : G, χ g * ψ (-g)) = 0 := by
    rw [sub_mul,one_mul,perm,sub_self]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr notOne)

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem scalar_cancel {c : ℂ} (hc : c ≠ 0) {a b : R}
    (h : algebraMap ℂ R c * a = algebraMap ℂ R c * b) : a = b := by
  have v : algebraMap ℂ R c⁻¹ * algebraMap ℂ R c = 1 := by
    rw [← map_mul,inv_mul_cancel₀ hc,map_one]
  calc
    a = algebraMap ℂ R c⁻¹ * (algebraMap ℂ R c * a) := by rw [← mul_assoc,v,one_mul]
    _ = b := by rw [h,← mul_assoc,v,one_mul]

omit [DecidableEq G] in
theorem order_ne : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)

/-- Character synthesis of the dual Fourier coefficients. -/
@[expose] def synth (d : AddChar G ℂ → R) (g : G) :=
  ∑ χ : AddChar G ℂ, algebraMap ℂ R (χ g) * d χ

omit [DecidableEq G] in
theorem recover (d : AddChar G ℂ → R) (ψ : AddChar G ℂ) :
    mode G (backward G) (synth G d) ψ =
      algebraMap ℂ R (Fintype.card G : ℂ) * d ψ := by
  unfold mode synth
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ χ : AddChar G ℂ, algebraMap ℂ R (∑ g : G, χ g * ψ (-g)) * d χ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      change algebraMap ℂ R (ψ (-g)) * (algebraMap ℂ R (χ g) * d χ) = _
      rw [map_mul]
      ring
    _ = _ := by simp [opposite,apply_ite,ite_mul]

omit [DecidableEq G] in
theorem synth_injective : Function.Injective (synth G (R:=R)) := by
  intro d e h
  funext ψ
  apply scalar_cancel (order_ne G)
  rw [← recover,← recover,h]

end Pencil
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
