module

public import Cyc22PaleyFourPulses
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Sum of waves at opposite multiples of the selected offset. -/
@[expose] def fourCos (q : C22ProjectiveRoot) (r : F) (i : Fin 5) : ℂ :=
  capWave q (r*fourRay i) + capWave q (-(r*fourRay i))

theorem four_cos_even (q : C22ProjectiveRoot) (z : F) (i j : Fin 5)
    {r : F} (hr : r ∈ fourWings z j) :
    fourCos q (r-z) i = fourCos q (fourRay j) i := by
  rcases Finset.mem_insert.mp hr with e|e
  · rw [e,add_sub_cancel_left]
  · rw [Finset.mem_singleton.mp e,show z-fourRay j-z = -(fourRay j) by ring]
    rw [fourCos,fourCos,neg_mul,neg_neg,add_comm]

theorem four_transform (q : C22ProjectiveRoot) (z w r : F) (i : Fin 5) (c d : ℂ) :
    ft q (fourA q z w i c d) r =
      capWave q (r*w) * (2*fourCos q (r-z) i - (c+d)) := by
  have h₁ : -(z*fourRay i) + r*(w+fourRay i) = r*w + (r-z)*fourRay i := by ring
  have h₂ : z*fourRay i + r*(w-fourRay i) = r*w + -((r-z)*fourRay i) := by ring
  rw [fourA,ft_sub,ft_add,Pi.sub_apply,Pi.add_apply,
    four_pulse_ft,four_pulse_ft,four_pulse_ft,mul_assoc,mul_assoc,
    ← capWave_add,← capWave_add,h₁,h₂,capWave_add,capWave_add,fourCos]
  ring

/-- Direct relation on the actual CRT words. Neither trigonometric
value is inverted; nontriviality is visible at w+fourRay i. -/
theorem four_synthesis (q : C22ProjectiveRoot) (z w : F) (i j k : Fin 5) :
    ∃ A B, ChannelsAt q (fourTriple w i) {w} (fourWings z j) (fourWings z k) A B := by
  let c := fourCos q (fourRay j) i
  let d := fourCos q (fourRay k) i
  refine ⟨fourA q z w i c d,fourPulse w (d-c),four_A_within _ _ _ _ _ _,
    four_B_within _ _,?_,?_,fun h => four_A_ne _ _ _ _ _ _ h.1⟩
  · intro r hr
    rw [ft_add,Pi.add_apply,four_transform,four_pulse_ft,four_cos_even q z i j hr]
    unfold c
    ring
  · intro r hr
    rw [ft_sub,Pi.sub_apply,four_transform,four_pulse_ft,four_cos_even q z i k hr]
    unfold d
    ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
