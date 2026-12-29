module

public import Cyc22ZeroRepeatOmittedFourth
public import Cyc22FiveNodeCoordinates01256
public import Cyc22ZeroRepeatExpPowers

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Polynomial Matrix
open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

theorem actual_centered_root {S : Finset K} (w : OmittedFive S)
    (hS : S.card = 5) (i : Fin 5) :
    (w.t i)^5+w.e2*(w.t i)^3-w.e3*(w.t i)^2+w.e4*w.t i-w.e5 = 0 := by
  have zero : (∏ x ∈ S, (w.t i-(x-omittedCenter S))) = 0 :=
    Finset.prod_eq_zero (w.listing i).property (sub_self _)
  rw [w.expand hS] at zero
  exact zero

theorem actual_omitted_e2 (o eps l : K) (hs : eps = 1 ∨ eps = -1)
    (hl : l ∉ level o eps) (w : OmittedFive ((level o eps)ᶜ.erase l)) :
    w.e2 = -(l-o)^2/2 := by
  let S := (level o eps)ᶜ.erase l
  let b := l-o
  have card : S.card = 5 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hl),
      Finset.card_compl,level_size o hs,ZMod.card]
  have raw : (∑ x ∈ S, (x-o)) = -b := by
    simpa only [pow_one] using omitted_raw_power o eps l hl 1 (Or.inl rfl)
  rw [Finset.sum_sub_distrib,Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at raw
  have cen : omittedCenter S = o-b/5 := by
    unfold omittedCenter
    have sum : (∑ x ∈ S, x) = 5*o-b := by linear_combination raw
    rw [sum,div_eq_mul_inv,div_eq_mul_inv,
      show (5 : K)⁻¹ = 9 from inv_eq_of_mul_eq_one_right (by decide)]
    have hchar : (5 : K)*9-1=0 := by decide
    linear_combination o*hchar
  have sums : w.p2 = b^2 := by
    calc
      _ = ∑ x : ↥S, (x.val - omittedCenter S)^2 := w.listing.sum_comp _
      _ = ∑ x ∈ S, (x-omittedCenter S)^2 :=
          Finset.sum_coe_sort S (fun x => (x-omittedCenter S)^2)
      _ = ∑ x ∈ S, ((x-o)+b/5)^2 := by
        rw [cen]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := (omitted_centered_powers o eps l hs hl).1
  have e : w.p2+2*w.e2 = 0 := by
    calc
      _ = (∑ i, w.t i)^2 := by
        simp only [OmittedFive.p2,OmittedFive.e2,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
          show (0 : Fin 4).succ = 1 by rfl, show (0 : Fin 3).succ.succ = 2 by rfl,
          show (0 : Fin 2).succ.succ.succ = 3 by rfl,
          show (0 : Fin 1).succ.succ.succ.succ = 4 by rfl]
        ring
      _ = 0 := by rw [w.sum_zero card]; simp
  rw [sums] at e
  change w.e2 = -b^2/2
  rw [div_eq_mul_inv,show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide)]
  have hchar : (1 : K)-6*2=0 := by decide
  linear_combination 6*e + w.e2*hchar

/-- The five exact degree-14 selected products with inverse factorial ratios
relative to 01234. The Vandermonde factors have not been divided out. -/
@[expose] def longFourthSelected (z L : Fin 5 → K) : K :=
  (mono5 z ![0,1,2,3,8]).det*(mono5 L ![0,1,2,3,8]).det*(1680 : K)⁻¹ +
  (mono5 z ![0,1,2,4,7]).det*(mono5 L ![0,1,2,4,7]).det*(840 : K)⁻¹ +
  (mono5 z ![0,1,2,5,6]).det*(mono5 L ![0,1,2,5,6]).det*(600 : K)⁻¹ +
  (mono5 z ![0,1,3,4,6]).det*(mono5 L ![0,1,3,4,6]).det*(360 : K)⁻¹ +
  (mono5 z ![0,2,3,4,5]).det*(mono5 L ![0,2,3,4,5]).det*(120 : K)⁻¹

/-- Raw selected quartic, not the logarithm. All five determinants retain
the given orders. Individually negative ratios occur twice and cancel. -/
theorem actual_centered_long_fourth_selected {Z : Finset K} (z : OmittedFive Z)
    (hZ : Z.card = 5) (o eps l : K) (hs : eps = 1 ∨ eps = -1)
    (hl : l ∉ level o eps) (L : OmittedFive ((level o eps)ᶜ.erase l)) :
    longFourthSelected z.t L.t =
      ((vand5 z.t).det*(vand5 L.t).det)*(-z.e4*(l-o)^4) := by
  have hL : ((level o eps)ᶜ.erase l).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hl),Finset.card_compl,
      level_size o hs,ZMod.card]
  have rz := actual_centered_root z hZ
  have rL := actual_centered_root L hL
  rw [longFourthSelected,
    ratio01238 z.t _ _ _ _ rz,ratio01238 L.t _ _ _ _ rL,
    ratio01247 z.t _ _ _ _ rz,ratio01247 L.t _ _ _ _ rL,
    det01256 z.t _ _ _ _ rz,det01256 L.t _ _ _ _ rL,
    ratio01346 z.t _ _ _ _ rz,ratio01346 L.t _ _ _ _ rL,
    ratio02345 z.t _ _ _ _ rz,ratio02345 L.t _ _ _ _ rL,
    actual_omitted_e2 o eps l hs hl L,omitted_centered_e4 o eps l hs hl L]
  simp only [show (1680 : K)⁻¹ = 7 from inv_eq_of_mul_eq_one_right (by decide),
    show (840 : K)⁻¹ = 3 from inv_eq_of_mul_eq_one_right (by decide),
    show (600 : K)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide),
      show (360 : K)⁻¹ = 7 from inv_eq_of_mul_eq_one_right (by decide),
    show (120 : K)⁻¹ = 10 from inv_eq_of_mul_eq_one_right (by decide),div_eq_mul_inv,
      show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide)]
  have hchar : (11 : K) = 0 := by decide
  linear_combination ((vand5 z.t).det * (vand5 L.t).det * (l-o)^4 *
    (32*z.e2^2 - 13*z.e4)) * hchar

/-- Lift only the exact centered selected-degree extraction. This is the
actual degree-14 coefficient of the original ordered five-by-five exp8
alternant (relative degree four); the extraction premise is separately named.
No short-column coefficient or weighted/clipped sum enters. -/
theorem actual_centered_long_fourth_coeff_of_extraction {Z : Finset K}
    (z : OmittedFive Z) (hZ : Z.card = 5) (o eps l : K)
    (hs : eps = 1 ∨ eps = -1) (hl : l ∉ level o eps)
    (L : OmittedFive ((level o eps)ᶜ.erase l))
    (select14 : (exp8 z.t L.t).det.coeff 14 =
      (288 : K)⁻¹ * longFourthSelected z.t L.t) :
    (exp8 z.t L.t).det.coeff 14 =
      ((288 : K)⁻¹*(vand5 z.t).det*(vand5 L.t).det)*(-z.e4*(l-o)^4) := by
  rw [select14,actual_centered_long_fourth_selected z hZ o eps l hs hl L]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
