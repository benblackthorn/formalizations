module

public import Cyc22PaleyBandSixBalancedSound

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

namespace Balanced

open Residues (delta squares)

open Skew (node)

variable (q : C22ProjectiveRoot) (s k h d : F)

theorem inside : Within (arcs s h squares) (voice q s k h d) := by
  intro x hx
  by_contra hn
  have w (j : F) (hj : j ∈ squares) : pulseAt q s k h d j x = 0 := by
    have he : x ≠ s+j*h := fun e => hn (e.symm ▸ arc_mem s h hj)
    exact ite_eq_right he
  apply hx
  simp only [voice,Pi.add_apply,w 1 (by decide),w 3 (by decide),w 9 (by decide),
    w 5 (by decide),w 4 (by decide),add_zero]

theorem live_voice (hh : h ≠ 0) (hd : d ≠ 0) : voice q s k h d ≠ 0 := by
  intro he
  have hv := congrFun he (s+1*h)
  have off (i : F) (hi : (1:F) ≠ i) : pulseAt q s k h d i (s+1*h) = 0 := by
    have hn : s+1*h ≠ s+i*h := fun he => hi (affine_inj s hh he)
    exact ite_eq_right hn
  simp only [voice,Pi.add_apply,off 3 (by decide),off 9 (by decide),
    off 5 (by decide),off 4 (by decide),add_zero,Pi.zero_apply] at hv
  rw [pulseAt,node,tip,fourPulse,SevenOne.point,ite_eq_left rfl] at hv
  exact mul_ne_zero (weight_ne q (mul_ne_zero hh hd)) (capWave_ne q _) hv

/-- Central tip with amplitude given by the rotor period difference. -/
@[expose] def centre := tip q s k 0 (delta (rotor q (h*d)))

theorem signed (hh : h ≠ 0) (hd : d ≠ 0) :
    ChannelsAt q (arcs s h squares) {s} (arcs k d plusKeys) (arcs k d minusKeys)
      (voice q s k h d) (centre q s k h d) := by
  refine ⟨inside q s k h d,centre_within q s k _,?_,?_,
    fun he => live_voice q s k h d hh hd he.1⟩
  · intro r hr
    rw [arcs] at hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    rw [ft_add,Pi.add_apply,voice_wave,centre,centre_wave,plus_value _ hj]
    ring
  · intro r hr
    rw [arcs] at hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    rw [ft_sub,Pi.sub_apply,voice_wave,centre,centre_wave,minus_value _ hj,sub_self]

end Balanced

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
