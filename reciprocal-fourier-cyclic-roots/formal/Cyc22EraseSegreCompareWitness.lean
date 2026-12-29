module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import Cyc22EraseSegreCompareIso
public import Mathlib.Algebra.Polynomial.Roots
public import Cyc22EraseSegreRadialLowest

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

theorem meet (P Q U : Param) (hp : ev (0:ℂ) P = 1) (hq : ev (0:ℂ) Q = 1) (hu : U ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ev t barrier ≠ 0 ∧ ev t P ≠ 0 ∧ ev t Q ≠ 0 ∧ ev t U ≠ 0 := by
  let N := barrier * (P * Q) * U
  have unit (A : Param) (h : ev (0:ℂ) A = 1) : A ≠ 0 := by
    intro zero
    rw [zero,map_zero] at h
    exact zero_ne_one h
  have nn : N ≠ 0 := mul_ne_zero
    (mul_ne_zero barrier_nonzero (mul_ne_zero (unit P hp) (unit Q hq))) hu
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset N.roots.toFinset
  have hit : ev t N ≠ 0 := by
    intro kill
    apply ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots nn).mpr
    change Polynomial.aeval t N = 0 at kill
    rw [Polynomial.aeval_def] at kill
    exact kill
  rw [show N = barrier * (P * Q) * U from rfl,map_mul,map_mul,map_mul] at hit
  have live : ev t barrier ≠ 0 := fun h => hit (by rw [h,zero_mul,zero_mul])
  refine ⟨t,?_,live,?_,?_,?_⟩
  · intro h
    apply live
    rw [h]
    exact barrier_zero
  · intro h
    exact hit (by rw [h,zero_mul,mul_zero,zero_mul])
  · intro h
    exact hit (by rw [h,mul_zero,mul_zero,zero_mul])
  · intro h
    exact hit (by rw [h,mul_zero])

/-- An actual noncentral parameter on the same pencil. No use of the
    simplicity open in the full space of 43 unrelated coordinates. -/
theorem witness (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    ∃ t : ℂ, t ≠ 0 ∧ ev t barrier ≠ 0 ∧
      Nonempty (Port q a t ≃ₐ[ℂ] Critical q (pencil t)) ∧
      Module.Finite ℂ (Critical q (pencil t)) ∧
      Module.finrank ℂ (Critical q (pencil t)) =
        Module.finrank ℂ ((finalPlane q a).Special q) := by
  obtain ⟨P,p0,openP⟩ := section_open hq rad k₀ ok
  obtain ⟨Q,q0,openQ,_⟩ := FibreBasis.second_open hq rad k₀ ok
  obtain ⟨U,nu,B,div⟩ := FibreBasis.radial_open hq rad k₀ ok
  obtain ⟨t,nt,live,hp,hQ,hU⟩ := meet P Q U p0 q0 nu
  have rg := radial_unit q a (t := t) (B := B) div hU
  obtain ⟨_,_,e,_⟩ := equivalent (q := q) (a := a) live rg (openP t hp)
  have port := openQ t hQ
  let : Module.Finite ℂ (Port q a t) := port.1
  refine ⟨t,nt,live,⟨e⟩,?_,?_⟩
  · exact Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective
  · exact e.toLinearEquiv.finrank_eq.symm.trans port.2

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
