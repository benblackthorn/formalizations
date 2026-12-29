module

public import Cyc22EraseSegreCompareBack

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Comparison on original letters. The two scalers are the respective
    inverses of the projected radial coordinate and of the section value. -/
theorem matched (ready : ev t barrier ≠ 0) {c : Port q a t} {v : Target q t}
    (hc : c * g q a t = 1) (hv : v * sectionAt q a t = 1) :
    ∃ (f : Port q a t →ₐ[ℂ] Target q t) (p : Target q t →ₐ[ℂ] Port q a t),
      (∀ x, p (f x) = x) ∧ (∀ y, f (p y) = y) ∧
      f (g q a t) = v ∧
      (∀ i j, f (F q a t i j) = v * (tensor q t).F i j) ∧
      (∀ i j, f (H q a t i j) = v * (tensor q t).H i j) ∧
      (∀ i, p (X q t i) = weightInv (Port q a t) t 0 * (c * F q a t i 0)) ∧
      (∀ i, p (Y q t i) = weightInv (Port q a t) t i * (c * F q a t 0 i)) ∧
      ∀ j, p (T q t j) = -(c * H q a t 0 j) := by
  obtain ⟨f,fg,fF,fH⟩ := forward (q := q) (a := a) ready hv
  obtain ⟨p,pv,pF,pH⟩ := backward (q := q) (a := a) ready hc
  have first : p v * c = 1 := by rw [← pv,← map_mul,hv,map_one]
  have second : f c * v = 1 := by rw [← fg,← map_mul,hc,map_one]
  have vread : p v = g q a t := by
    calc
      _ = p v * (c * g q a t) := by rw [hc,mul_one]
      _ = _ := by rw [← mul_assoc,first,one_mul]
  refine ⟨f,p,?_,?_,fg,fF,fH,original_rows (q := q) (a := a) (p := p) ready pF pH⟩
  · intro x
    refine port_fixed (q := q) (a := a) (t := t) (p.comp f) ?_ ?_ ?_ x
    · change p (f (g q a t)) = _
      rw [fg,vread]
    · intro i j
      change p (f (F q a t i j)) = _
      rw [fF,map_mul,pF,← mul_assoc,first,one_mul]
    · intro i j
      change p (f (H q a t i j)) = _
      rw [fH,map_mul,pH,← mul_assoc,first,one_mul]
  · intro y
    refine target_fixed (q := q) ready (f.comp p) ?_ ?_ y
    · intro i j
      change f (p ((tensor q t).F i j)) = _
      rw [pF,map_mul,fF,← mul_assoc,second,one_mul]
    · intro i j
      change f (p ((tensor q t).H i j)) = _
      rw [pH,map_mul,fH,← mul_assoc,second,one_mul]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
