module

public import Cyc22EraseSegreCompareForward

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

theorem backward (ready : ev t barrier ≠ 0) {c : Port q a t} (hc : c * g q a t = 1) :
    ∃ p : Target q t →ₐ[ℂ] Port q a t, p (sectionAt q a t) = c ∧
      (∀ i j, p ((tensor q t).F i j) = c * F q a t i j) ∧
      ∀ i j, p ((tensor q t).H i j) = c * H q a t i j := by
  let m := rescale ((Pencil.sheetAt q a).push (project q a t)) c
  obtain ⟨p,f,h⟩ := realize_products t m (param q a t) hc rfl rfl ready
  have read (i j : G) : p ((tensor q t).F i j) = c * F q a t i j := f i j
  refine ⟨p,?_,read,h⟩
  calc
    _ = c * reference (F q a t) (finalPlane q a).coeff := by
      unfold sectionAt
      rw [read_ref]
      unfold reference
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only
      rw [read]
      ac_rfl
    _ = c := by rw [projected,mul_one]

theorem original_rows (ready : ev t barrier ≠ 0) {c : Port q a t}
    {p : Target q t →ₐ[ℂ] Port q a t}
    (f : ∀ i j, p ((tensor q t).F i j) = c * F q a t i j)
    (h : ∀ i j, p ((tensor q t).H i j) = c * H q a t i j) :
    (∀ i, p (X q t i) = weightInv (Port q a t) t 0 * (c * F q a t i 0)) ∧
    (∀ i, p (Y q t i) = weightInv (Port q a t) t i * (c * F q a t 0 i)) ∧
    ∀ j, p (T q t j) = -(c * H q a t 0 j) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [X_read q ready,map_mul,weightInv,p.commutes,f]; rfl
  · intro i
    rw [Y_read q ready,map_mul,weightInv,p.commutes,f]; rfl
  · intro j
    rw [T_read,map_neg,h]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
