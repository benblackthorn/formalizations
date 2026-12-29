module

public import Cyc22PaleySixFieldWave
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem nonzero_input (q : C22ProjectiveRoot) (k z : F) {l d : F}
    (hl : l ≠ 0) (hd : d ≠ 0) : evenWord q k l z d ≠ 0 := by
  have hi (i : F) (hn : i ≠ 0) : k ≠ k+i*l := by
    intro e
    have hz : i*l = 0 := add_left_cancel (e.symm.trans (add_zero k).symm)
    exact mul_ne_zero hn hl hz
  intro h
  have he := congrFun h k
  simp only [evenWord,atom,fourPulse,SevenOne.point,Pi.sub_apply,Pi.zero_apply,zero_mul,add_zero,
    ite_eq_right (hi 4 (by decide)),ite_eq_right (hi 5 (by decide)),ite_true,
    zero_sub,sub_zero] at he
  exact neg_ne_zero.mpr (mul_ne_zero (first_sine q (mul_ne_zero hl hd))
    (capWave_ne q _)) he

/-- Direct dependence in the two actual parity channels.
The site labels and all phases in the witness use the same q. -/
theorem synthesis (q : C22ProjectiveRoot) (k z : F) {l d : F}
    (hl : l ≠ 0) (hd : d ≠ 0) :
    ChannelsAt q (X k l) (Y k l) (longer z d) (shorter z d)
      (evenWord q k l z d) (oddWord q k l z d) := by
  refine ⟨even_within q k l z d,odd_within q k l z d,?_,?_,
    fun h => nonzero_input q k z hl hd h.1⟩
  · intro x hx
    rw [← long_read,arcs] at hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    rw [ft_add,Pi.add_apply,even_wave,odd_wave,← mul_add,common_plus _ hr,mul_zero]
  · intro x hx
    rw [← small_read,arcs] at hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := common (rotor q (l*d)) hr
    rw [ft_sub,Pi.sub_apply,even_wave,odd_wave,ha,hb,sub_self]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
