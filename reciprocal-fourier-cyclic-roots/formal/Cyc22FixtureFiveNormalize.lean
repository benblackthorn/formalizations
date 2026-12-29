module

public import Cyc22FixtureFiveProbe

public section

/- Normalize an actual nonzero first row hole; cyclically move it
into that position if needed. The lift restores every scalar, not
just a quotient count. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {K : Type} [Field K] [CharZero K] {W : K}
    {N : Finset F} {x y z : F}

private theorem anchor_rows (hw : IsPrimitiveRoot W 11) (choose : Candidate N)
    (hx : x≠0) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (vanish : folded (wave W) spike N x y z=0) :
    Allowed N {x,y,z} := by
  let u := x⁻¹*y
  let v := x⁻¹*z
  have hu : x*u=y := by rw [show u=x⁻¹*y by rfl,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  have hv : x*v=z := by rw [show v=x⁻¹*z by rfl,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  have a : 1≠u := by
    intro h
    rw [← h,mul_one] at hu
    exact xy hu
  have b : 1≠v := by
    intro h
    rw [← h,mul_one] at hv
    exact xz hv
  have c : u≠v := by
    intro h
    rw [h,hv] at hu
    exact yz hu.symm
  have norm : folded (wave (wave W x)) spike N 1 u v=0 := by
    rw [folded_scale hw hx,mul_one,hu,hv,vanish]
  have test := contrast_zero (wave_primitive hw hx) norm
  have scaled := (fixed_rows choose a b c test).scale hx
  simpa only [Finset.image_insert,Finset.image_singleton,mul_one,hu,hv] using scaled

theorem classify_rows (hw : IsPrimitiveRoot W 11)
    (size : N.card=4) (away : Outside N)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (vanish : folded (wave W) spike N x y z=0) :
    Allowed N {x,y,z} := by
  have choice := classify_column hw size away xy xz yz vanish
  by_cases hx : x=0
  · have hy : y≠0 := fun h => xy (hx.trans h.symm)
    have rot : folded (wave W) spike N y z x = 0 :=
      (folded_rotate N x y z).trans vanish
    have eq : ({y,z,x} : Finset F) = {x,y,z} := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    rw [← eq]
    exact anchor_rows hw choice hy yz xy.symm xz.symm rot
  · exact anchor_rows hw choice hx xy xz yz vanish

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
