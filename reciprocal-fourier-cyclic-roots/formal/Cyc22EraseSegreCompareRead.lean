module

public import Cyc22EraseSegreCompareCharge

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

theorem target_fixed (ok : ev t barrier ≠ 0) (p : Target q t →ₐ[ℂ] Target q t)
    (F : ∀ i j, p ((tensor q t).F i j) = (tensor q t).F i j)
    (H : ∀ i j, p ((tensor q t).H i j) = (tensor q t).H i j)
    (z : Target q t) : p z = z := by
  have letters (l : LengthInterface.Slot) :
      p (decode q t (MvPolynomial.X l)) = decode q t (MvPolynomial.X l) := by
    rcases l with i | i | j
    · change p (X q t i) = X q t i
      rw [X_read q ok,map_mul,weightInv,p.commutes,F]
    · change p (Y q t i) = Y q t i
      rw [Y_read q ok,map_mul,weightInv,p.commutes,F]
    · change p (T q t j) = T q t j
      rw [T_read,map_neg,H]
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (written q t) z
  change decode q t P = z at hP
  rw [← hP]
  clear hP z
  induction P using MvPolynomial.induction_on with
  | C b =>
    change p (decode q t (algebraMap ℂ (ChartPoly ℂ) b)) = decode q t (algebraMap ℂ _ b)
    rw [(decode q t).commutes,p.commutes]
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | mul_X P i hP => rw [map_mul,map_mul,hP,letters]

theorem realize_products (t : ℂ) (m : SegreFamily q R)
    (s : m.s = algebraMap ℂ R t) (hg : m.g = 1)
    (mu : m.μ = pivotZero.μ) (nu : m.ν = pivotZero.ν) (ok : ev t barrier ≠ 0) :
    ∃ p : Target q t →ₐ[ℂ] R, (∀ i j, p ((tensor q t).F i j) = m.F i j) ∧
      ∀ i j, p ((tensor q t).H i j) = m.H i j := by
  obtain ⟨U,V,W,r,F,H⟩ :=
    Pencil.extract m hg mu nu (weightInv R t) (by rw [s]; exact compensate R ok)
  rw [s] at r F
  obtain ⟨p,hx,hy,ht⟩ := realize (q := q) (t := t) r
  refine ⟨p,?_,?_⟩
  · intro i j
    change p (X q t i * twist (algebraMap ℂ (Target q t) t) (Y q t) j) = _
    simp only [twist,map_mul,map_add,map_one,p.commutes,hx,hy]
    exact F i j
  · intro i j
    change p (-(X q t i * T q t j)) = _
    rw [map_neg,map_mul,hx,ht]
    exact H i j

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
