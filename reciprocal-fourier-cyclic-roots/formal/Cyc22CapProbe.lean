module

public import Cyc22CapWave
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

/-- Fourier value modulated by the shift towards the chosen centre. -/
@[expose] def probe (q : C22ProjectiveRoot) (A : Signal) (h x r : F) : ℂ :=
  ft q A r * capWave q ((h-r)*x)

/-- The inverse test at an actual missing majority site, with a
common frequency origin h. No choice of a kernel-basis vector. -/
theorem probe_zero (q : C22ProjectiveRoot) {X : Keys} {A : Signal}
    (ha : Within X A) (h : F) {x : F} (hx : x ∉ X) :
    (∑ r : F, probe q A h x r) = 0 := by
  have hw (r u : F) :
      A u * capWave q (r*u) * capWave q ((h-r)*x) =
      A u * capWave q (h*x) * capWave q (r*(u-x)) := by
    rw [mul_assoc,mul_assoc,← capWave_add,← capWave_add,
      show r*u+(h-r)*x = h*x+r*(u-x) by ring]
  simp only [probe,ft_wave,Finset.sum_mul,hw]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.mul_sum]
  by_cases hux : u = x
  · have hz : A u = 0 := by
      by_contra hn
      exact hx (hux ▸ ha u hn)
    rw [hz,zero_mul,zero_mul]
  · rw [capWave_sum q (sub_ne_zero.mpr hux),mul_zero]

theorem probe_spike (q : C22ProjectiveRoot) {B : Signal} {y : F}
    (hb : Within {y} B) (h x r : F) :
    probe q B h x r = B y * capWave q (h*y) * capWave q ((r-h)*(y-x)) := by
  have he : ft q B r = B y * capWave q (r*y) := by
    rw [ft_wave]
    refine Finset.sum_eq_single y ?_ ?_
    · intro u _ hne
      have hz : B u = 0 := by
        by_contra hn
        exact hne (Finset.mem_singleton.mp (hb u hn))
      rw [hz,zero_mul]
    · exact fun hn => (hn (Finset.mem_univ y)).elim
  rw [probe,he,mul_assoc,mul_assoc,← capWave_add,← capWave_add,
    show r*y+(h-r)*x = h*y+(r-h)*(y-x) by ring]

/-- Translate the selected residues by minus the centre. -/
@[expose] def recentre (h : F) (C : Keys) : Keys := C.image fun r => r-h

theorem probe_spectrum (q : C22ProjectiveRoot) {B : Signal} {y : F}
    (hb : Within {y} B) (h x : F) (C D : Keys) :
    (∑ r ∈ C, probe q B h x r) - (∑ r ∈ D, probe q B h x r) =
    B y * capWave q (h*y) *
      spectrum (c22ActualCRTPrimeRoot q) (recentre h C) (recentre h D) (y-x) := by
  have hi : Function.Injective (fun r : F => r-h) := by
    intro i j e
    simpa only [sub_add_cancel] using congrArg (fun k => k+h) e
  rw [Legendre.Kary.Signed.C22PrimeNewton.spectrum,recentre,recentre,
    Finset.sum_image hi.injOn,Finset.sum_image hi.injOn,
    mul_sub,Finset.mul_sum,Finset.mul_sum]
  simp only [probe_spike q hb,capWave]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
