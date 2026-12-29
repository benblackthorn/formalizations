module

public import Cyc22PaleyBandSixUpperScalePair

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

variable {P N : Keys} {u v w z : F}

theorem no_match (p : Three P u w) (n : Three N v 0) (hw : w ≠ 0) : u ≠ v := by
  obtain ⟨i,hv,_⟩ := symmetric n
  obtain ⟨l,_,hu,_⟩ := scale p hw
  intro e
  apply squares_ne (x := 2*l) (four_ray_ne i)
  calc
    _ = 4*l^2 := by ring
    _ = _ := hu.symm.trans (e.trans hv)

theorem skew_sum (p : Three P u w) (n : Three N v z)
    (hw : w ≠ 0) (hz : z ≠ 0) : u+v ≠ 0 := by
  obtain ⟨l,_,hu,_⟩ := scale p hw
  obtain ⟨r,hr,hv,_⟩ := scale n hz
  intro e
  have h : u = -v := by rw [← zero_sub,← e]; ring
  apply squares_ne (x := 2*l) (mul_ne_zero (by decide : (2:F) ≠ 0) hr)
  calc
    _ = u := by rw [hu]; ring
    _ = -v := h
    _ = _ := by rw [hv]; ring

theorem axial_sum (p : Three P u 0) (n : Three N v 0) : u+v ≠ 0 := by
  obtain ⟨i,hi,_⟩ := symmetric p
  obtain ⟨j,hj,_⟩ := symmetric n
  intro he
  apply squares_ne (x := fourRay i) (four_ray_ne j)
  have h : u = -v := by rw [← zero_sub,← he]; ring
  calc
    _ = -u := by rw [hi,neg_neg]
    _ = v := by rw [h,neg_neg]
    _ = _ := hj

/-- Equal linear coefficients force the ordered opposite triple
pair. The recovered scale is attached to the positive triple. -/
theorem opposite_pair (p : Three P u w) (n : Three N u z) (hd : P ≠ N) :
    ∃ l : F, l ≠ 0 ∧ P = X (-3*l) l ∧ N = Y (-3*l) l := by
  have hw : w ≠ z := by
    intro e
    subst z
    exact hd (roots_unique p n)
  have hw' : w ≠ 0 := by
    rintro rfl
    exact no_match n p (Ne.symm hw) rfl
  have hz' : z ≠ 0 := by
    rintro rfl
    exact no_match p n hw' rfl
  have e : (w-z)*(w+z) = 0 := by
    calc
      _ = w^2-z^2 := by ring
      _ = 0 := sub_eq_zero.mpr (((product_relation p).resolve_left hw').trans
        ((product_relation n).resolve_left hz').symm)
  have he := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hw)
  have h : z = -w := by rw [← zero_sub,← he]; ring
  obtain ⟨l,hl,hu,hv⟩ := scale p hw'
  rw [hu,hv] at p
  rw [hu,h,hv] at n
  exact ⟨l,hl,read_X hl p,read_Y hl n⟩

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
