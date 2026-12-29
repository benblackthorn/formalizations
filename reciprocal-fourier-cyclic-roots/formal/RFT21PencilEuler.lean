module

public import RFT21PencilDual

public section

/- Euler on the full marks recovers the omitted derivative at the
   actual anchor. The same pairing removes one redundant graph row. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Sum of the time coefficient and the synthesized character coefficients. -/
@[expose] def gradient (d : Label G → R) (g : G) :=
  d (.inl g) + synth G (fun χ => d (.inr χ)) g

omit [DecidableEq G] in
theorem euler (x : G → R) (d : Label G → R) :
    (∑ g, x g * gradient G d g) = ∑ l, forms G x l * d l := by
  rw [Fintype.sum_sum_type]
  change (∑ g, x g * (d (.inl g) + synth G (fun χ => d (.inr χ)) g)) =
    (∑ g, x g * d (.inl g)) +
      ∑ χ, mode G (forward G) x χ * d (.inr χ)
  simp only [mul_add,Finset.sum_add_distrib,synth,mode,Finset.mul_sum,Finset.sum_mul]
  apply congrArg (fun v => (∑ g, x g * d (.inl g)) + v)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro g _
  change x g * (algebraMap ℂ R (χ g) * d (.inr χ)) =
    algebraMap ℂ R (χ g) * x g * d (.inr χ)
  ring

theorem gradient_against (z : G → R) (g : G) :
    gradient G (against G z) g = 0 := by
  let p (t : G) : R := if t = g then 1 else 0
  have h := (euler G p (against G z)).trans (annihilates_over G p z)
  simpa [p,ite_mul] using h

/-- Removal of the negative group-order factor from the time coefficients. -/
@[expose] def unscale (d : Label G → R) (g : G) :=
  algebraMap ℂ R ((-(Fintype.card G : ℂ))⁻¹) * d (.inl g)

omit [DecidableEq G] in
theorem unscale_against (z : G → R) : unscale G (against G z) = z := by
  funext g
  change algebraMap ℂ R ((-(Fintype.card G : ℂ))⁻¹) *
    (algebraMap ℂ R (-(Fintype.card G : ℂ)) * z g) = z g
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (neg_ne_zero.mpr (order_ne G)),map_one,one_mul]

theorem against_unscale (d : Label G → R) (h : ∀ g, gradient G d g = 0) :
    against G (unscale G d) = d := by
  have t (g : G) : against G (unscale G d) (.inl g) = d (.inl g) := by
    change algebraMap ℂ R (-(Fintype.card G : ℂ)) *
      (algebraMap ℂ R ((-(Fintype.card G : ℂ))⁻¹) * d (.inl g)) = d (.inl g)
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (neg_ne_zero.mpr (order_ne G)),map_one,one_mul]
  have b : (fun χ => against G (unscale G d) (.inr χ)) = fun χ => d (.inr χ) := by
    apply synth_injective G
    funext g
    have r := gradient_against G (unscale G d) g
    unfold gradient at r
    rw [t g] at r
    exact add_left_cancel (r.trans (h g).symm)
  funext l
  cases l with
  | inl g => exact t g
  | inr χ => exact congrFun b χ

end Pencil
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
