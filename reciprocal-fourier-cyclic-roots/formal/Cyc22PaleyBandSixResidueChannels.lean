module

public import Cyc22PaleyBandSixResidueLive
import Mathlib.Data.Finset.Image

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

namespace Residues

variable (q : C22ProjectiveRoot) (z k h d : F) (b : Bool)

/-- Main rotor word with scale and sign selected by a bit. -/
@[expose] def mainWord := word q z k h (scale b*d) (sign b)

/-- Signed difference of rotor periods at the selected scale. -/
@[expose] def amount := sign b * delta (rotor q (h*(scale b*d)))

/-- Central tip with the negative of the signed period difference. -/
@[expose] def sideWord := tip q z k 0 (-(amount q h d b))

theorem on_tone (r : F) :
    ft q (mainWord q z k h d b) (k+r*d) =
    capWave q (r*d*z) * response (rotor q (h*(scale b*d))) (sign b) (factor b*r) := by
  have he := word_wave q z k h (scale b*d) (sign b) (factor b*r)
  rw [rescale] at he
  exact he

theorem residue_channels (hh : h ≠ 0) (hd : d ≠ 0) :
    ChannelsAt q (arcs z h squares) {z} (arcs k d (highs b)) (shorter k d)
      (mainWord q z k h d b) (sideWord q z k h d b) := by
  refine ⟨word_within q z k h (scale b*d) (sign b),
    centre_within q z k (-(amount q h d b)),?_,?_,
    fun he => word_live q z k hh (mul_ne_zero (scale_ne b) hd) b he.1⟩
  · intro r hr
    rw [arcs] at hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    rw [ft_add,Pi.add_apply,on_tone,sideWord,centre_wave,at_highs _ hi,amount]
    ring
  · intro r hr
    rw [← small_read,arcs] at hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    rw [ft_sub,Pi.sub_apply,on_tone,sideWord,centre_wave,at_lows _ b hi,amount,sub_self]

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
