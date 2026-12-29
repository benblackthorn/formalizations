module

public import Cyc22TwelveSingleSevenMoment
public import Cyc22TwelveGauss
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

/-- Erase the original zero frequency independently of the marked correction.
    The function s itself is unrestricted at zero. -/
theorem delta (q : C22ProjectiveRoot) {s f : K → ℂ} {t : K}
    (ht : t ≠ 0) (a d : ℂ)
    (hs : ∀ v, v ≠ 0 → s v = a * f v + (if v = t then d else 0)) (x : K) :
    moment q s x = a * dual q f x + d * phase q (-(x*t)) - a * f 0 := by
  have he : Finset.univ.erase (0 : K) = Finset.univ.filter (fun v : K => v ≠ 0) := by
    ext i
    simp
  unfold moment
  rw [he,Finset.sum_filter]
  calc
    _ = ∑ v : K, (a * (f v * phase q (-(x*v))) +
        (if v = t then d * phase q (-(x*t)) else 0) -
        (if v = 0 then a * f 0 else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h0 : v = 0
      · subst v
        simp [Ne.symm ht,phase_zero]
      rw [ite_eq_left h0,hs v h0,ite_eq_right h0]
      by_cases hv : v = t
      · subst v; simp; ring
      · simp [hv]; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      simp [dual]

theorem moment_flip (q : C22ProjectiveRoot) {s : K → ℂ} {t : K} {a : ℂ}
    (ht : t ≠ 0)
    (hs : ∀ v, v ≠ 0 → s v = if v = t then -a * chi v else a * chi v) (x : K) :
    moment q s x = (a*tau q) * chi x + (-2*a*chi t) * phase q ((-t)*x) := by
  have h (v : K) (hv : v ≠ 0) :
      s v = a * chi v + (if v = t then -2*a*chi t else 0) := by
    rw [hs v hv]
    by_cases e : v = t
    · subst v; simp; ring
    · simp [e]
  rw [delta q (f:=chi) ht a (-2*a*chi t) h,chi_zero,chi_dual,show -(x*t) = -t*x by ring]
  ring

theorem moment_shift (q : C22ProjectiveRoot) {s : K → ℂ} {k : K} {a d : ℂ}
    (hk : k ≠ 0)
    (hs : ∀ v, v ≠ 0 → s v = if v = -k then d else a * chi (v+k)) (x : K) :
    moment q s x = phase q (k*x) * (d + (a*tau q)*chi x) - a*chi k := by
  have h (v : K) (hv : v ≠ 0) :
      s v = a * chi (v-(-k)) + (if v = -k then d else 0) := by
    rw [hs v hv]
    by_cases e : v = -k
    · subst v; simp [chi_zero]
    · simp [e]
  rw [delta q (f:=fun i => chi (i-(-k))) (neg_ne_zero.mpr hk) a d h,
    shifted_dual,show -(x * -k) = k*x by ring,zero_sub,neg_neg]
  ring

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
