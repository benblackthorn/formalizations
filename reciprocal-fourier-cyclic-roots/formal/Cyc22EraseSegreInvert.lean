module

public import Cyc22EraseSegreRaw

public section

/- The original bilinear inverse. The negative label is on i,
   not a conjugation in an arbitrary commutative algebra. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {q : ℂ}

/-- Negative inverse Fourier transform with factor one over twenty-two. -/
@[expose] def backward (q : ℂ) (D : G → R) (j : G) : R :=
  algebraMap ℂ R (-((22 : ℂ)⁻¹)) * ∑ i, algebraMap ℂ R (phase q (-i) j) * D i

theorem map_backward (ρ : R →ₐ[ℂ] T) (q : ℂ) (D : G → R) (j : G) :
    ρ (backward q D j) = backward q (ρ ∘ D) j := by
  simp only [backward,map_mul,map_sum,ρ.commutes,Function.comp_apply]

theorem dual_sum (hq : IsPrimitiveRoot q 22) (U : G → R) (j : G) :
    (∑ i, algebraMap ℂ R (phase q (-i) j) * dual q U i) =
      algebraMap ℂ R (22 : ℂ) * U j := by
  let a := algebraMap ℂ R
  calc
    _ = ∑ i : G, ∑ l : G, a (phase q l i * phase q (-i) j) * U l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dual,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      change a (phase q (-i) j) * (a (phase q l i) * U l) = _
      rw [map_mul]
      ring
    _ = ∑ l : G, a (∑ i : G, phase q l i * phase q (-i) j) * U l := by
      rw [Finset.sum_comm]
      simp only [map_sum,Finset.sum_mul]
    _ = ∑ l : G, if l = j then a 22 * U j else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [orthogonal hq]
      by_cases e : l = j <;> simp [e]
    _ = _ := by simp [a]

theorem of_annihilator (hq : IsPrimitiveRoot q 22) (D U : G → R)
    (eqn : ∀ i, D i + dual q U i = 0) (j : G) : backward q D j = U j := by
  have rel (i : G) : D i = -dual q U i := by
    calc
      _ = D i + dual q U i - dual q U i := by ring
      _ = _ := by rw [eqn i,zero_sub]
  have neg (i : G) : algebraMap ℂ R (phase q (-i) j) * D i =
      -(algebraMap ℂ R (phase q (-i) j) * dual q U i) := by rw [rel,mul_neg]
  simp only [backward,neg,Finset.sum_neg_distrib,dual_sum hq]
  rw [map_neg,neg_mul_neg,← mul_assoc,← map_mul,inv_mul_cancel₀ (by norm_num : (22:ℂ) ≠ 0),
    map_one,one_mul]

theorem freq_read (d : Plane) (hq : IsPrimitiveRoot q 22) (i j : G) :
    backward q (d.F q i) j = d.H q i j :=
  of_annihilator hq (d.F q i) (d.H q i)
    (((d.moving q).push (specialize (d.moving q).s)).annihilate i) j

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
