module

public import RFT21NegativeGraph

public section

/- Both inputs are algebra-valued. No conjugation of either tuple,
   and no extension of a linear operator to a ring map. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem column_over (p : G → R) (h : G) :
    (∑ χ : AddChar G ℂ,
      mode G (forward G) p χ * algebraMap ℂ R (backward G χ h)) =
      algebraMap ℂ R (Fintype.card G : ℂ) * p h := by
  simp only [mode,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g : G, algebraMap ℂ R (if g=h then (Fintype.card G : ℂ) else 0) * p g := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← pair G g h,map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [map_mul,mul_right_comm]
    _ = _ := by simp [apply_ite,ite_mul]

theorem bilinear (p y : G → R) :
    (∑ χ : AddChar G ℂ, mode G (forward G) p χ * mode G (backward G) y χ) =
      algebraMap ℂ R (Fintype.card G : ℂ) * ∑ g : G, p g * y g := by
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ g : G,
        (mode G (forward G) p χ * algebraMap ℂ R (backward G χ g)) * y g := by
      apply Finset.sum_congr rfl
      intro χ _
      change mode G (forward G) p χ * (∑ g : G, algebraMap ℂ R (backward G χ g) * y g) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.sum_mul,column_over G p g,mul_assoc]

theorem annihilates_over (p y : G → R) :
    (∑ l : Label G, forms G p l * against G y l) = 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ g : G, p g * (algebraMap ℂ R (-(Fintype.card G : ℂ)) * y g)) +
    (∑ χ : AddChar G ℂ, mode G (forward G) p χ * mode G (backward G) y χ) = 0
  rw [bilinear G p y,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro g _
  rw [map_neg]
  ring

omit [DecidableEq G] in
theorem projected_form (π : R →ₗ[ℂ] R) (x : G → R) (l : Label G) :
    forms G (π ∘ x) l = π (forms G x l) := by
  cases l with
  | inl g => rfl
  | inr χ =>
    change mode G (forward G) (π ∘ x) χ = π (mode G (forward G) x χ)
    simp only [mode,map_sum,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro g _
    simpa only [Algebra.smul_def] using (π.map_smul (forward G χ g) (x g)).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
