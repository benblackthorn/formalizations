module

public import ConductorDescent.Interval.Peak.Trace

/-!
# An eigenvalue large enough to account for the trace
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

namespace Setup

variable {k : Bool → Bool → G → ℝ}

open WithLp

private theorem squares {I : Type u} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.IsHermitian) :
    (A * A).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs =>
    rw [h.spectral_theorem,← map_mul,diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,
      Matrix.trace_diagonal]
  simp [Complex.mul_re,sq]

theorem large (h : Setup k) :
    ∃ (r : ℝ) (v : Bool × G → ℂ), v ≠ 0 ∧ block k *ᵥ v = r • v ∧
      4 * (Fintype.card G:ℝ)^2 ≤ 6 * (Fintype.card G:ℝ) * r := by
  classical
  let e := h.psd.isHermitian
  obtain ⟨i,_,top⟩ := Finset.exists_max_image univ e.eigenvalues univ_nonempty
  refine ⟨e.eigenvalues i, (e.eigenvectorBasis i).ofLp,
    (ofLp_eq_zero 2).ne.2 (e.eigenvectorBasis.orthonormal.ne_zero i),
    e.mulVec_eigenvectorBasis i,?_⟩
  have s : ∑ j, e.eigenvalues j = 6*(Fintype.card G:ℝ) := by
    have id := congrArg Complex.re (e.trace_eq_sum_eigenvalues.symm.trans h.trace)
    simpa using id
  apply h.square_trace.trans
  rw [squares e,← s,sum_mul]
  apply sum_le_sum
  intro j hj
  rw [sq]
  exact mul_le_mul_of_nonneg_left (top j hj) (h.psd.eigenvalues_nonneg j)

end Setup

end Full

end ConductorDescent.Interval.Peak
