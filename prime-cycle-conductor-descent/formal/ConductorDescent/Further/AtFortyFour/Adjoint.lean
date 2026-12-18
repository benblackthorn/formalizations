module

public import ConductorDescent.Further.AtFortyFour.Time
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Star.BigOperators

/-!
# Orthogonal translates

For complex coefficients, a product with the adjoint detects the sum
of squared moduli at the identity. Thus two factors with zero cross-correlation
also have zero ordinary convolution.
-/

public section

namespace ConductorDescent.FortyFour

open MonoidAlgebra Finset

variable {G : Type*} [Fintype G] [CommGroup G]

/-- Conjugate the coefficients and invert the time indices to form the group algebra adjoint. -/
@[expose]
noncomputable def adj (f : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  direct fun x => star (f.coeff x⁻¹)

theorem read_adj (f : MonoidAlgebra ℂ G) (x : G) :
    (adj f).coeff x = star (f.coeff x⁻¹) :=
  read_direct _ _

theorem adj_twice (f : MonoidAlgebra ℂ G) : adj (adj f) = f := by
  apply MonoidAlgebra.ext
  ext x
  rw [read_adj, read_adj, inv_inv, star_star]

theorem adj_mul (f g : MonoidAlgebra ℂ G) : adj (f*g) = adj f * adj g := by
  apply MonoidAlgebra.ext
  ext x
  rw [read_adj, read_convolution, star_sum, read_convolution]
  apply Fintype.sum_equiv (Equiv.inv G)
  intro y
  simp only [Equiv.inv_apply, read_adj, star_mul, inv_inv, mul_inv_rev]
  rw [mul_comm x⁻¹, mul_comm]

theorem positive_definite (f : MonoidAlgebra ℂ G) (h : f * adj f = 0) : f = 0 := by
  have eq := congrArg (fun g : MonoidAlgebra ℂ G => g.coeff 1) h
  have norm (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj _
  change (f * adj f).coeff 1 = 0 at eq
  have sum (a : G → ℝ) : ∑ x, (a x : ℂ) = ((∑ x, a x : ℝ) : ℂ) :=
    (map_sum Complex.ofRealHom a univ).symm
  simp only [read_convolution, read_adj, mul_one, inv_inv, norm, sum,
    Complex.ofReal_eq_zero] at eq
  apply MonoidAlgebra.ext
  ext x
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp eq x (mem_univ _))

theorem remove_adj (f g : MonoidAlgebra ℂ G) (h : f * adj g = 0) : f * g = 0 := by
  apply positive_definite
  rw [adj_mul, mul_comm (adj f), mul_mul_mul_comm, h, zero_mul]

theorem complex_square_zero (f : MonoidAlgebra ℂ G) (h : f ^ 2 = 0) : f = 0 := by
  apply positive_definite
  apply remove_adj
  rw [adj_twice, ← pow_two]
  exact h

end ConductorDescent.FortyFour
