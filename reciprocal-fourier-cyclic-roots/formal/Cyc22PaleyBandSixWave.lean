module

public import Cyc22PaleyBandSixVisit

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

/-- The row centre is z, the column centre is k. -/
@[expose] def tip (q : C22ProjectiveRoot) (z k a : F) (x : ℂ) : Signal :=
  fourPulse (z+a) (x * capWave q (-(k*(z+a))))

/-- Two tips at opposite representatives of an indexed direction. -/
@[expose] def wing (q : C22ProjectiveRoot) (z k : F) (t : ℂ) (i : Fin 5) (x : ℂ) : Signal :=
  tip q z k (fourRay i) x + tip q z k (-fourRay i) (t*x)

/-- Weighted pair of waves at opposite multiples of a radius. -/
@[expose] def score (q : C22ProjectiveRoot) (t : ℂ) (i : Fin 5) (r : F) : ℂ :=
  capWave q (r*fourRay i) + t * capWave q (-(r*fourRay i))

/-- Union of the wings along two radius indices. -/
@[expose] def arms (z : F) (i j : Fin 5) := fourWings z i ∪ fourWings z j

variable (q : C22ProjectiveRoot) (z k a r : F) (t : ℂ) (i : Fin 5) (x : ℂ)

theorem tip_wave :
    ft q (tip q z k a x) (k+r) = capWave q (r*z) * (x * capWave q (r*a)) := by
  rw [tip,four_pulse_ft,mul_assoc,← capWave_add,
    show -(k*(z+a))+(k+r)*(z+a) = r*z+r*a by ring,capWave_add]
  ring

theorem centre_wave :
    ft q (tip q z k 0 x) (k+r) = capWave q (r*z) * x := by
  rw [tip_wave,mul_zero,capWave_zero,mul_one]

theorem centre_within : Within {z} (tip q z k 0 x) := by
  rw [tip,add_zero]
  exact four_B_within _ _

theorem wing_wave :
    ft q (wing q z k t i x) (k+r) = capWave q (r*z) * (x * score q t i r) := by
  rw [wing,ft_add,Pi.add_apply,tip_wave,tip_wave,mul_neg,score]
  ring

theorem wing_within : Within (fourWings z i) (wing q z k t i x) := by
  intro a ha
  by_contra hn
  simp only [fourWings,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg,not_or] at hn
  apply ha
  simp only [wing,tip,fourPulse,SevenOne.point,Pi.add_apply,ite_eq_right hn.1,
      ite_eq_right hn.2,zero_add]

theorem centre_out : tip q z k 0 x (z+fourRay i) = 0 := by
  by_contra hn
  have h := Finset.mem_singleton.mp (centre_within q z k x _ hn)
  exact four_ray_ne i (add_left_cancel (h.trans (add_zero z).symm))

theorem read_wing (h : wing q z k t i x (z+fourRay i) = 0) : x = 0 := by
  have he := four_separate z i
  rw [sub_eq_add_neg] at he
  simp only [wing,tip,fourPulse,SevenOne.point,Pi.add_apply,ite_true,ite_eq_right he,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (capWave_ne q _)

theorem score_even : score q 1 i (-r) = score q 1 i r := by
  rw [score,score,neg_mul,neg_neg,one_mul,one_mul,add_comm]

theorem score_odd : score q (-1) i (-r) = -score q (-1) i r := by
  rw [score,score,neg_mul,neg_neg]
  ring

theorem centre_odd : score q (-1) i 0 = 0 := by
  rw [score,zero_mul,neg_zero]
  ring

theorem score_live (u : Fin 5) : score q (-1) i (fourRay u) ≠ 0 := by
  have h := first_sine q (mul_ne_zero (four_ray_ne u) (four_ray_ne i))
  simpa only [sine,rotor,one_mul,neg_mul,sub_eq_add_neg,score] using h

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
