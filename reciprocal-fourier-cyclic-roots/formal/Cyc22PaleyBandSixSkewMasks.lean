module

public import Cyc22PaleyBandSixSkewSignal
public import Cyc22PaleyBandSixMirrors
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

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

namespace Skew

theorem skew_channels (q : C22ProjectiveRoot) (z k : F) {h : F} (hh : h ≠ 0) (d : F) :
    ChannelsAt q (arcs z h crest) {z} (arcs k d poles) (shorter k d)
      (potential q z k h d + potential q z k h d - spike q z k h d)
      (spike q z k h d) := by
  refine ⟨?_,centre_within q z k _,?_,?_,?_⟩
  · intro x hx
    by_cases he : potential q z k h d x = 0
    · have h₁ : spike q z k h d x ≠ 0 := by
        intro h₁
        exact hx (by rw [Pi.sub_apply,Pi.add_apply,he,h₁,zero_add,sub_zero])
      have hz := Finset.mem_singleton.mp (centre_within q z k (response q (h*d) 1) x h₁)
      rw [hz]
      simpa only [zero_mul,add_zero] using arc_mem z h (S := crest) (t := 0) (by decide)
    · exact potential_within q z k h d _ he
  · intro r hr
    rw [arcs] at hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    rw [sub_add_cancel,ft_add,Pi.add_apply,potential_wave,pole_zero q _ hi,mul_zero,zero_add]
  · intro r hr
    rw [← small_read,arcs] at hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    have e : response q (h*d) i = response q (h*d) 1 := by
      simp only [normD,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · rfl
      · exact (twin_value q _).symm
    rw [ft_sub,Pi.sub_apply,ft_sub,Pi.sub_apply,ft_add,Pi.add_apply,
      potential_wave,spike_wave,e]
    ring
  · rintro ⟨he,hs⟩
    apply potential_live q z k h d hh
    funext x
    rw [hs,sub_zero] at he
    have hx := congrFun he x
    rw [Pi.add_apply,Pi.zero_apply,← two_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left two_ne_zero

/-- Translation, one of ten directions and an orientation bit. -/
abbrev Tilt := F × Fin 10 × Bool

/-- Oriented mask of the translated skew arcs. -/
@[expose] def tilted : Tilt → Shore
  | (z,r,b) => facing (arcs z (step r) crest) {z} b

/-- Paired mask at the radius and orientation of a column label. -/
@[expose] def paired : ColLabel → Shore
  | (k,i,c) => facing (arcs k (fourRay i) poles) (shorter k (fourRay i)) c

theorem crest_size (z : F) (r : Fin 10) :
    (arcs z (step r) crest).card = 5 := by rw [arc_card z (step_ne r)]; decide

theorem poles_size (k : F) (i : Fin 5) :
    (arcs k (fourRay i) poles).card = 4 := by rw [arc_card k (four_ray_ne i)]; decide

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
