module

public import PolynomialSums
import PSEvalProofs
import PSRare

/-! Uniform gradient counts at a fixed point. -/

public section
noncomputable section
namespace PolynomialSums

variable {n D : ℕ}

private theorem exists_constant_gradient (hD : 1 ≤ D) (v : V n) :
    ∃ p : Coeff n D, ∀ x, grad p x = v := by
  obtain ⟨p, hp⟩ := exists_eval_prod_affine (D := D) {()}
    (fun _ => (dotProductBilin F F v).toAffineMap) (by rw [Finset.card_singleton]; exact hD)
  simp only [Finset.prod_singleton] at hp
  change ∀ x : V n, eval p x = v ⬝ᵥ x at hp
  refine ⟨p, fun x => ?_⟩
  funext i
  rw [grad, hp, hp, dotProduct_add, dotProduct_single_one, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]

/-- Adding a linear form of slope `z - y` maps the gradient fiber at `y` bijectively onto
the fiber at `z`. -/
theorem uniform_gradient_of_shift (hD : 1 ≤ D) (x y z : V n) :
    Nat.card {f : Coeff n D // grad f x = y} = Nat.card {f : Coeff n D // grad f x = z} := by
  obtain ⟨p, hp⟩ := exists_constant_gradient hD (z - y)
  have shift (f : Coeff n D) : grad (f + p) x = grad f x + (z - y) := by
    rw [← hp x]
    funext i
    simp only [Pi.add_apply, fun g : Coeff n D => grad_eq_sum_tangent g x i, add_mul,
      Finset.sum_add_distrib]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight p) ?_)
  intro f
  rw [Equiv.coe_addRight, shift, ← eq_sub_iff_add_eq, sub_sub_cancel]

/-- At each point the coefficient vectors split equally among all possible gradients. -/
theorem gradient_uniform : GradientUniform := by
  intro n D hD x y
  have total := Nat.card_congr (Equiv.sigmaFiberEquiv fun f : Coeff n D => grad f x)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Coeff n D)] at total
  rw [mul_comm]
  simpa only [fun z => uniform_gradient_of_shift hD x z y, Finset.sum_const, cube_size,
    smul_eq_mul] using total

end PolynomialSums
