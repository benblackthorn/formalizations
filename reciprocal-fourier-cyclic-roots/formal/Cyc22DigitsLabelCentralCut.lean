module

public import Cyc22DigitsLabelCentralGate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Coeff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A physical rank defect of at least two survives ONE arbitrary
homogeneous scalar constraint on the leading row relation. -/
theorem cut (M : Matrix ι κ F) (hn : Fintype.card ι = 11) (hk : M.rank ≤ 9)
    (g : (ι → F) →ₗ[F] F) :
    ∃ c : ι → F, c ≠ 0 ∧ (∑ i, c i • M.row i) = 0 ∧ g c = 0 := by
  let f := M.transpose.mulVecLin
  let G := g.comp (LinearMap.ker f).subtype
  have hdim : Module.finrank F F < Module.finrank F (LinearMap.ker f) := by
    have h := f.finrank_range_add_finrank_ker
    unfold f at h
    rw [Matrix.finrank_range_mulVecLin] at h
    rw [Matrix.rank_transpose,Module.finrank_pi,hn] at h
    rw [CommSemiring.finrank_self]
    unfold f
    omega
  by_contra he
  apply LinearMap.ker_ne_bot_of_finrank_lt (f := G) hdim
  rw [Submodule.eq_bot_iff]
  intro c hc
  apply Subtype.ext
  change c.val = 0
  by_contra hnz
  refine he ⟨c.val,hnz,?_,(LinearMap.mem_ker.mp hc : G c = 0)⟩
  have hv : M.transpose.mulVecLin c.val = 0 := LinearMap.mem_ker.mp c.property
  funext j
  rw [Finset.sum_apply]
  have ht := congrFun hv j
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum] at ht
  exact (Finset.sum_congr rfl fun i _ =>
    show c.val i * M i j = M.transpose j i * c.val i from mul_comm _ _).trans ht

/-- Restrict a leading relation to one actual parity block, then
read one coefficient in the ordinary (not binomial) polynomial. -/
@[expose] def selector {n : ℕ} (t : Fin n → ι) (k : ℕ) : (ι → F) →ₗ[F] F :=
  (Polynomial.lcoeff F k).comp
    ({toFun := fun c => Tie.poly (fun i => c (t i))
      map_add' := by
        intro c d
        simp only [Tie.poly,Pi.add_apply,add_div,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        simp only [Tie.poly,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,
          mul_div_assoc,mul_smul] } : (ι → F) →ₗ[F] Polynomial F)

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
