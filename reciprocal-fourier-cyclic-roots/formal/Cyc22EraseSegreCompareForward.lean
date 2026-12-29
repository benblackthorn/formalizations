module

public import Cyc22EraseSegreCompareProjection
public import Cyc22EraseSegreSectionParameter

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Reference form of the final plane applied to the actual tensor. -/
abbrev sectionAt (q a t : ℂ) :=
  reference (tensor q t).F (finalPlane q a).coeff

theorem section_open (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    ∃ P : Param, ev (0:ℂ) P = 1 ∧
      ∀ t : ℂ, ev t P ≠ 0 → ∃ v : Target q t, v * sectionAt q a t = 1 := by
  obtain ⟨P,hP,read⟩ := graph_open hq rad k₀ ok
  refine ⟨P,hP,?_⟩
  intro t live
  let r : ℂ →ₐ[ℂ] Target q t :=
    { toRingHom := algebraMap ℂ (Target q t), commutes' := fun _ => rfl }
  refine read (actual q t) (r ((ev t P)⁻¹)) ?_
  change r ((ev t P)⁻¹) * Polynomial.aeval (r t) P = 1
  rw [Polynomial.aeval_algHom_apply]
  change r ((ev t P)⁻¹) * r (ev t P) = 1
  rw [← map_mul,inv_mul_cancel₀ live,map_one]

theorem forward (ready : ev t barrier ≠ 0) {v : Target q t}
    (unit : v * sectionAt q a t = 1) :
    ∃ f : Port q a t →ₐ[ℂ] Target q t, f (g q a t) = v ∧
      (∀ i j, f (F q a t i j) = v * (tensor q t).F i j) ∧
      ∀ i j, f (H q a t i j) = v * (tensor q t).H i j := by
  obtain ⟨π,s,pF,pH⟩ := Pencil.encode (tensor q t) rfl rfl rfl
    (weightInv (Target q t) t) (compensate (Target q t) ready)
  have value : π (Pencil.window q a) = sectionAt q a t := by
    unfold Pencil.window sectionAt
    simp only [reference,map_sum,map_mul,π.commutes,pF]
  obtain ⟨u,us,ug,uF,uH⟩ := Pencil.section_lift (q := q) (a := a) π v (by rw [value]; exact unit)
  have hz : u (cut q a t) = 0 := by
    rw [cut,FibreBasis.translated,map_sub,us,s,u.commutes]
    exact sub_self _
  obtain ⟨f,read⟩ := evaluate_zero u (cut q a t) hz
  refine ⟨f,(read _).trans ug,?_,?_⟩
  · intro i j
    unfold F project
    rw [read,uF,pF]
  · intro i j
    unfold H project
    rw [read,uH,pH]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
