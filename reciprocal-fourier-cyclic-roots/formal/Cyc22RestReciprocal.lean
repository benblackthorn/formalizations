module

public import Cyc22RestUnitRows

/-! A degree-four reciprocal in the parameter, not inversion in the polynomial ring. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.IntegralJet
  renaming tune_bundle → tune_read

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

theorem reciprocal5 (v : F[X]) (hv : v.coeff 0 ≠ 0) :
    ∃ c : F[X], ∀ j : ℕ, j ≤ 4 → (c*v).coeff j = if j = 0 then 1 else 0 := by
  let l := C ((v.coeff 0)⁻¹)
  let t := 1-l*v
  have ht : t.coeff 0 = 0 := by
    simp [t,l,hv]
  have hd : X ∣ t := by
    rw [← pow_one (X : F[X])]
    refine X_pow_dvd_iff.mpr ?_
    intro i hi
    rw [show i = 0 by omega]
    exact ht
  let c := (1+t+t^2+t^3+t^4)*l
  have he : 1-c*v = t^5 := by
    have hl : l*v = 1-t := by unfold t; ring
    change 1-((1+t+t^2+t^3+t^4)*l)*v = t^5
    rw [mul_assoc,hl]
    ring
  have hz : X^5 ∣ 1-c*v := by
    rw [he]
    obtain ⟨d,h⟩ := hd
    exact ⟨d^5, by rw [h,mul_pow]⟩
  refine ⟨c, ?_⟩
  intro j hj
  have hh := X_pow_dvd_iff.mp hz j (by omega)
  rw [coeff_sub] at hh
  simpa [coeff_one,eq_comm] using (sub_eq_zero.mp hh).symm

variable {U V : Keys} {a b : F}

theorem scaled_rows {q : C22ProjectiveRoot} {A B : Signal}
    (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (hg : Good a b)
    (h : ChannelsAt q U V (bright a b) (shadow a b) A B) :
    ∃ f g : Weights, (∀ j : ℕ, j ≤ 4 → (g 2).coeff j = if j = 0 then 1 else 0) ∧
      ∀ s : Shot a b, X^10 ∣ bundle u f s.site + C (-5*(s.side : F))*bundle v g s.site := by
  obtain ⟨f,g,hd,hw⟩ := unit_rows u v hu hv hg h
  obtain ⟨c,hc⟩ := reciprocal5 (g 2) hd
  refine ⟨tune c f,tune c g,hc,?_⟩
  intro s
  rw [tune_read,tune_read,mul_left_comm (C _) c,← mul_add]
  exact dvd_mul_of_dvd_right (hw s) _

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
