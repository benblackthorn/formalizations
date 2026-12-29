module

public import Cyc22PaleyBandSixDuet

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

/-- Two even row channels. The ±u,±v equations have the same sign,
whereas the ±w equation has the opposite sign. -/
theorem even_channels (q : C22ProjectiveRoot) (z k : F)
    {i j : Fin 5} (h : i ≠ j) (u v w : Fin 5) :
    ∃ A B, ChannelsAt q (insert z (arms z i j)) {z}
      (arms k u v) (fourWings k w) A B := by
  let c (l : Fin 5) (r : F) := score q 1 l r
  obtain ⟨x,y,hn,he⟩ := two_slots
    (c i (fourRay u)-c i (fourRay v)) (c j (fourRay u)-c j (fourRay v))
  let g (r : F) := x * c i r + y * c j r
  have huv : g (fourRay u) = g (fourRay v) := by
    dsimp only [g]
    linear_combination he
  have gs (r : F) : g (-r) = g r := by
    dsimp only [g,c]
    rw [score_even,score_even]
  let a := -(g (fourRay u) + g (fourRay w))
  let b := g (fourRay w) - g (fourRay u)
  let A := tip q z k 0 a + duet q z k 1 i j (2*x) (2*y)
  let B := tip q z k 0 b
  have hw (r : F) : ft q A (k+r) = capWave q (r*z) * (a + 2*g r) := by
    dsimp only [A,g,c]
    rw [ft_add,Pi.add_apply,centre_wave,duet_wave]
    ring
  have ht (r : F) : ft q B (k+r) = capWave q (r*z) * b := centre_wave q z k r b
  have hv : A ≠ 0 :=
    duet_ne q z k 1 i j (2*x) (2*y) h
      (hn.imp (mul_ne_zero two_ne_zero) (mul_ne_zero two_ne_zero)) (tip q z k 0 a)
      (centre_out q z k i a) (centre_out q z k j a)
  refine ⟨A,B,joined_within q z k 1 i j (2*x) (2*y) a,centre_within q z k b,?_,?_,
    fun he => hv he.1⟩
  · intro r hr
    have hp (d : F) (hd : g d = g (fourRay u)) : ft q (A+B) (k+d) = 0 := by
      rw [ft_add,Pi.add_apply,hw,ht,hd]
      dsimp only [a,b]
      ring
    simp only [arms,fourWings,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,sub_eq_add_neg] at hr
    rcases hr with ((rfl|rfl)|(rfl|rfl))
    · exact hp (fourRay u) rfl
    · exact hp _ (gs _)
    · exact hp _ huv.symm
    · exact hp _ ((gs _).trans huv.symm)
  · intro r hr
    have hm (d : F) (hd : g d = g (fourRay w)) : ft q (A-B) (k+d) = 0 := by
      rw [ft_sub,Pi.sub_apply,hw,ht,hd]
      dsimp only [a,b]
      ring
    simp only [fourWings,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg] at hr
    rcases hr with rfl|rfl
    · exact hm (fourRay w) rfl
    · exact hm _ (gs _)

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
