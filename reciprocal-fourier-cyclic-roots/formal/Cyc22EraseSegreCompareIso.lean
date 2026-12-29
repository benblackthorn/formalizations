module

public import Cyc22EraseSegreCompareBoth

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Genuine quotient comparison. The graph-section hypothesis is supplied
    by section_open on its own principal open, not by a pointwise test. -/
theorem equivalent (ready : ev t barrier ≠ 0)
    (unit_g : ∃ c : Port q a t, c * g q a t = 1)
    (section_unit : ∃ v : Target q t, v * sectionAt q a t = 1) :
    ∃ (c : Port q a t) (v : Target q t) (e : Port q a t ≃ₐ[ℂ] Critical q (pencil t)),
      c * g q a t = 1 ∧ v * sectionAt q a t = 1 ∧ e (g q a t) = v ∧
      (∀ i j, e (F q a t i j) = v * (tensor q t).F i j) ∧
      (∀ i j, e (H q a t i j) = v * (tensor q t).H i j) ∧
      (∀ i, e.symm (X q t i) = weightInv (Port q a t) t 0 * (c * F q a t i 0)) ∧
      (∀ i, e.symm (Y q t i) = weightInv (Port q a t) t i * (c * F q a t 0 i)) ∧
      ∀ j, e.symm (T q t j) = -(c * H q a t 0 j) := by
  obtain ⟨v,hv⟩ := section_unit
  obtain ⟨c,hc⟩ := unit_g
  obtain ⟨f,p,left,right,fg,fF,fH,pX,pY,pT⟩ :=
    matched (q := q) (a := a) ready hc hv
  have bij : Function.Bijective f := by
    refine ⟨?_,fun y => ⟨p y,right y⟩⟩
    intro x y h
    exact (left x).symm.trans ((congrArg p h).trans (left y))
  let e := AlgEquiv.ofBijective f bij
  have inverse (y : Target q t) : e.symm y = p y := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (right y).symm
  refine ⟨c,v,e,hc,hv,fg,fF,fH,?_,?_,?_⟩
  · intro i
    rw [inverse,pX]
  · intro i
    rw [inverse,pY]
  · intro j
    rw [inverse,pT]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
