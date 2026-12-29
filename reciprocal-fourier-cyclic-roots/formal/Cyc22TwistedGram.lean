module

public import Cyc22GateSlide
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

open scoped BigOperators

/- The RIGHT Gram is indexed by V×V. Thus erasing one column of
   F[A,V] changes the determinant size, not the set summed over. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Gate.Root
open Polynomial
open scoped ComplexOrder

variable {z : ℂ}

theorem periodic (hz : IsPrimitiveRoot z 22) (n : ℕ) : z^(n%22) = z^n := by
  calc
    _ = z^(n%22) * (z^22)^(n/22) := by rw [hz.pow_eq_one,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

/-- At residue zero this exponent is 22, with value one, not zero. -/
theorem backwards (hz : IsPrimitiveRoot z 22) (n : ℕ) :
    z ^ (22 - n%22) = star (z^n) := by
  have nz : z ≠ 0 := by
    intro e
    have h := hz.pow_eq_one
    rw [e,zero_pow (by decide : 22 ≠ 0)] at h
    exact zero_ne_one h
  have h : (starRingEnd ℂ) z * z = 1 := by
    simpa [hz.norm'_eq_one (by decide)] using Complex.conj_mul' z
  have bound := Nat.le_of_lt (Nat.mod_lt n (by decide : 0 < 22))
  rw [← periodic hz n]
  apply mul_right_cancel₀ (pow_ne_zero (n%22) nz)
  change z ^ (22 - n%22) * z^(n%22) = (starRingEnd ℂ) (z^(n%22)) * z^(n%22)
  rw [← pow_add,Nat.sub_add_cancel bound,hz.pow_eq_one,map_pow,← mul_pow,h,one_pow]

/-- Monomial product representing two Fourier entries with the first exponent reversed. -/
@[expose] def product (i j k : G) : ℤ[X] :=
  X ^ (22 - (i.val*j.val)%22) * X ^ (i.val*k.val)

/-- Polynomial Gram matrix formed by summing over the selected rows. -/
@[expose] def gram (A V : Finset G) : Matrix ↥V ↥V ℤ[X] :=
  Matrix.of fun j k => ∑ i : ↥A, product i.val j.val k.val

theorem evaluated (hz : IsPrimitiveRoot z 22) (A V : Finset G) :
    (aeval z : ℤ[X] →ₐ[ℤ] ℂ).mapMatrix (gram A V) =
      (subFourier z A V).conjTranspose * subFourier z A V := by
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_apply]
  change aeval z (∑ i : ↥A, product i.val j.val k.val) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [product,map_mul,map_pow,map_pow,aeval_X,backwards hz,Matrix.conjTranspose_apply]; rfl

private theorem full {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ) :
    Fintype.card I ≤ B.rank ↔ B.det ≠ 0 := by
  have eq : Fintype.card I ≤ B.rank ↔ B.rank = Fintype.card I :=
    ⟨fun h => Nat.le_antisymm (Matrix.rank_le_card_width B) h,fun e => e.ge⟩
  rw [eq,← Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

theorem clear_det (hz : IsPrimitiveRoot z 22) (A V : Finset G) :
    Clear z A V ↔ aeval z (gram A V).det ≠ 0 := by
  rw [clear_iff,← Matrix.rank_conjTranspose_mul_self (subFourier z A V),
    ← evaluated hz A V,← Fintype.card_coe V,full,← AlgHom.map_det]

end Cyc22.LengthInterface.Boundary.Gate.Root
end
