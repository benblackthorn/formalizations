module

public import Cyc22RestBundles

/-! A common unit factor for both signs and all nine columns. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {U V : Keys} {a b : F}

theorem minor_unit (v : IntegralDual V) (w : Fin 8 → F[X])
    {d : F[X]} (hd : d.coeff 0 ≠ 0) : (minW v d w 2).coeff 0 ≠ 0 := by
  have he : minW v d w 2 = unitFactor^3 * adjust v 2 2 d := by
    change C (scale v 2) * unitFactor^3 * d = unitFactor^3*(C (scale v 2)*unitFactor^0*d)
    ring
  have hc : (unitFactor^3).coeff 0 = 1 := by
    rw [pow_succ,sq,mul_coeff_zero,mul_coeff_zero,unitFactor_zero,one_mul,one_mul]
  rw [he,mul_coeff_zero,hc,one_mul]
  exact adjust_unit v (by decide) hd

theorem signed_sum (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (w : Fin 8 → F[X]) (d : F[X])
    (s : Shot a b) :
    bundle u (majW u w) s.site +
      C (-5*(s.side : F))*bundle v (minW v d w) s.site =
      unitFactor^5 * (d*atInt parameter ((board u v a b).high s) +
        ∑ i, atInt parameter ((board u v a b).body s i)*w i) := by
  rw [maj_sum u hu,min_sum v hv,oct_sum]
  have hc (i : ℤ) : atInt parameter (C i) = C (i : F) := by rw [atInt_C,map_intCast]
  simp only [board,oct, Fin.coe_ofNat_eq_mod, Nat.reduceMod,map_mul,hc,
    Int.cast_neg,Int.cast_ofNat]
  ring

theorem unit_rows {q : C22ProjectiveRoot} {A B : Signal}
    (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (hg : Good a b)
    (h : ChannelsAt q U V (bright a b) (shadow a b) A B) :
    ∃ f g : Weights, (g 2).coeff 0 ≠ 0 ∧ ∀ s : Shot a b,
      X^10 ∣ bundle u f s.site + C (-5*(s.side : F))*bundle v g s.site := by
  obtain ⟨d,w,hd,hs⟩ := board_lift u v hu hv hg h
  refine ⟨majW u w,minW v d w,minor_unit v w hd,?_⟩
  intro s
  rw [signed_sum u v hu hv]
  exact dvd_mul_of_dvd_right (hs s) _

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
