module

public import Cyc22SixSingleSplit
public import Cyc22SixSingleNormalize

/-! Specialize the rank witness on each original column, then normalize. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {M D : Finset F} {α β : Fin 2}
  {y k z l : F} {A B : F → ℂ}

theorem signed_child (h : ChannelsAt q M {y,y+k} (keys V 0) (keys V 1) A B)
    (hk : k ≠ 0) (hy : y ∈ M) (hc : ColumnsAt V D β z l) :
    SignedChild q M D y k l (splice q β y z A B) (2 * shared β y B)
      (side q β y k z B) := by
  refine ⟨?_, splice_nontrivial q h.left h.right h.nontrivial β z⟩
  intro w hw hw'
  obtain ⟨_, _, _, _, hall, hread⟩ := hc
  obtain ⟨j, hj, hjw⟩ := hall w hw hw'
  have hm := column_equation h hj
  rw [centred_majority q h.left y z, centred_minority q hk h.right β _ z,
    ← mul_add] at hm
  have he := (mul_eq_zero.mp hm).resolve_left (capWave_ne q _)
  have hd := (hread j hj).2.2
  rw [← hd, hjw] at he
  rw [mix, splice_signal q hy]
  calc
    _ = signal q M y (centre q y z A) w + shared β y B +
          side q β y k z B * (1 - 2*digit D w) * capWave q (w*k) -
          (signal q M y (centre q y z A) w + (1 - 2*digit D w) *
            (shared β y B + side q β y k z B * capWave q (w*k))) := by ring
    _ = _ := by rw [he, sub_zero]

/-- Supplying the original layouts is enough: the normalized equation is
a consequence of the rank-seven child and the actual power mask. -/
theorem actual_equations (hp : (U,V) ∈ positiveSites q 8 9)
    (hr : RowsAt U (keys U α) α y k) (hoff : y+k ∉ keys U α)
    (hN : keys U (opposite α) = {y,y+k})
    (hc : ColumnsAt V D β z l) (hd : PowerMask D l) :
    ∃ (C : F → ℂ) (b : ℂ), OldEquations q (keys U α) D y k l C b := by
  obtain ⟨A,B,h⟩ := oriented_channels hp α
  rw [hN] at h
  have hs := signed_child h hr.1 hr.2.2.1 hc
  exact ⟨_, _, normalize_signed hc.1 hr.1 hoff hr.2.1 hd hc.2.1 hs⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
