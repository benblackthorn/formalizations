module

public import Cyc22RestCharge

/-! Physical ten equations supply the unit lift through the selected eight. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_plus
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_less

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {U V : Keys} {a b : F} {q : C22ProjectiveRoot} {A B : Signal}

theorem shot_zero (h : ChannelsAt q U V (bright a b) (shadow a b) A B)
    (s : Shot a b) : ft q A s.site + s.side*ft q B s.site = 0 := by
  cases s with
  | light t ht =>
    have hh := h.plus t ht
    rw [ft_plus] at hh
    simpa only [Shot.site,Shot.side,Int.cast_one,one_mul] using hh
  | dark t ht =>
    have hh := h.minus t ht
    rw [ft_less] at hh
    simpa only [Shot.site,Shot.side,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg]
      using hh

theorem physical_relation (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3)
    (h : ChannelsAt q U V (bright a b) (shadow a b) A B) :
    (board u v a b).dependent q := by
  refine ⟨charge q u v A B, u.D*multiplier q V B 2,
    charge_live q u v hu hv h.left h.right h.nontrivial, ?_⟩
  intro s
  rw [charge_sum q u v hu hv h.left h.right,shot_zero h s,mul_zero]

theorem board_lift (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (hg : Good a b)
    (h : ChannelsAt q U V (bright a b) (shadow a b) A B) :
    ∃ (d : F[X]) (w : Fin 8 → F[X]), d.coeff 0 ≠ 0 ∧ ∀ s : Shot a b,
      X^10 ∣ d*atInt parameter ((board u v a b).high s) +
        ∑ i, atInt parameter ((board u v a b).body s i)*w i :=
  Table.lift_rows (physical_pivot u v hu hv hg) (physical_relation u v hu hv h)
    parameter_divisible

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
