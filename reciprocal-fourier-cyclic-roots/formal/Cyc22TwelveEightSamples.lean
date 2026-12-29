module

public import Cyc22TwelveEightMinority

/-! Retain the sign of each column after the common frequency shift. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_sum
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_difference

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem Frame.sample {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F}
    {A B : Signal} (fr : Frame U V X t h)
    (g : ChannelsAt q X {t} (keys V 0) (keys V 1) A B) (v : F) (hv : v ≠ 0) :
    signal q (Plane.shift q h A) v =
      -(Plane.shift q h B t) * algebraMap ℚ ℂ (shade V h v) * phase q (t * v) := by
  have b : ft q B (v + h) = Plane.shift q h B t * phase q (t * v) := by
    rw [← Plane.shift_read]
    exact spike_read (Plane.shift_within q h g.right) q v
  rw [signal_link, Plane.shift_read]
  rcases fr.cover hv with p | p
  · have a := g.plus (v + h) p
    rw [ft_sum] at a
    rw [eq_neg_of_add_eq_zero_left a, b, (positive_iff V h hv).mpr p, map_one]
    ring
  · have a := g.minus (v + h) p
    rw [ft_difference] at a
    rw [sub_eq_zero.mp a, b, (fr.negative_iff hv).mpr p, map_neg, map_one]
    ring

/-- The signed nonzero frequencies, evaluated at an offset of an omitted majority row. -/
@[expose] noncomputable def response (q : C22ProjectiveRoot) (V : Shore) (h z : F) : ℂ :=
  ∑ v : F, algebraMap ℚ ℂ (shade V h v) * phase q (-(z * v))

theorem zero_sample (q : C22ProjectiveRoot) {S : Signal} {V : Shore} {t h : F} {b : ℂ}
    (hs : ∀ v : F, v ≠ 0 →
      signal q S v = -b * algebraMap ℚ ℂ (shade V h v) * phase q (t * v)) (x : F) :
    11 * S x = signal q S 0 - b * response q V h (x - t) := by
  have one (v : F) : signal q S v * phase q (-(x * v)) =
      (if v = 0 then signal q S 0 else 0) -
      b * (algebraMap ℚ ℂ (shade V h v) * phase q (-((x - t) * v))) := by
    by_cases hv : v = 0
    · subst v
      simp [shade_zero, phase_zero]
    · rw [ite_eq_right hv, hs v hv, show -((x - t) * v) = t * v + -(x * v) by ring, phase_add]
      ring
  rw [← inverse_left q S x, dual]
  calc
    _ = ∑ v : F, ((if v = 0 then signal q S 0 else 0) -
        b * (algebraMap ℚ ℂ (shade V h v) * phase q (-((x - t) * v)))) :=
      Finset.sum_congr rfl (fun v _ => one v)
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [response]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
