module

import RFT41C14SixSplitLift
public import RFT41C14BoundaryNodes

public section

/- In the residue field, equal degrees on both bits give plus and
   minus. Subtract them before testing either Pascal block. -/
open RF.T41.Fourteen renaming seven_root → wave_primitive

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
open Polynomial
open scoped Classical
attribute [local instance] RF.T41.Fourteen.primeSeven

variable {n m k : ℕ} {q : ℂ}

variable (A : Cut n) (B : Cut m) (C : Cut n) (D : Cut m)

theorem residue_kernel (le : m ≤ n) (z : Ix n m → K)
    (zero : ∀ i, (∑ j, aeval (1:K) (table A B C D i j) * z j) = 0) :
    z = 0 := by
  let v := fun i : Fin n => z (.inl i)
  let w := fun j : Fin m => z (.inr j)
  have long (i : Fin n) : line A v i.val + line B w i.val = 0 := by
    have h := zero (.inl i)
    rw [Fintype.sum_sum_type] at h
    change (∑ j, aeval (1:K) (term C i (A.pow j)) * v j) +
      (∑ j, aeval (1:K) (term C i (B.pow j)) * w j) = 0 at h
    simp only [at_residue] at h
    exact h
  have short (i : Fin m) : line A v i.val - line B w i.val = 0 := by
    have h := zero (.inr i)
    rw [Fintype.sum_sum_type] at h
    change (∑ j, aeval (1:K) (term D i (A.pow j)) * v j) +
      (∑ j, aeval (1:K) (-term D i (B.pow j)) * w j) = 0 at h
    simp only [map_neg,at_residue,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg] at h
    exact h
  have w0 : w = 0 := by
    apply line_zero B
    intro i
    have same := sub_eq_zero.mp (short i)
    have h : line A v i.val + line B w i.val = 0 := long ⟨i.val,by omega⟩
    rw [same,← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  have v0 : v = 0 := by
    apply line_zero A
    intro i
    have h := long i
    rw [w0] at h
    simpa [line] using h
  funext i
  cases i with
  | inl i => exact congrFun v0 i
  | inr i => exact congrFun w0 i

theorem exact_det (le : m ≤ n) (hq : IsPrimitiveRoot q 14) :
    ((aeval (-q) : ℤ[X] →ₐ[ℤ] ℂ).mapMatrix (table A B C D)).det ≠ 0 := by
  let M := (aeval (1:K) : ℤ[X] →ₐ[ℤ] K).mapMatrix (table A B C D)
  have inj : Function.Injective M.mulVec := by
    intro v w h
    apply sub_eq_zero.mp
    apply residue_kernel A B C D le
    intro i
    change (∑ j, M i j * ((v-w) j)) = 0
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h i)
  have ok : M.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp inj))
  intro zero
  rw [← AlgHom.map_det] at zero
  have bad := reduce_at_one (wave_primitive hq) (table A B C D).det zero
  rw [AlgHom.map_det] at bad
  exact ok bad

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
