module

public import Cyc22BandEightConstantMasks
public import Cyc22BandEightConstantSupport
public import Cyc22TwelveSite

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantFourier

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (bit bit_zero bit_one opp opp_ne chi chi_minus up)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (fork)
open ConstantRows (level level_iff different)

theorem opposite_bit (β : Fin 2) : bit (opp β) = - bit β := by
  rcases bits β with rfl | rfl
  · have h : opp 0 = 1 := (bits (opp 0)).resolve_left (opp_ne 0)
    rw [h,bit_zero,bit_one]
  · have h : opp 1 = 0 := (bits (opp 1)).resolve_right (opp_ne 1)
    rw [h,bit_zero,bit_one,neg_neg]

theorem nonzero_mark {s : K} (hs : s = 1 ∨ s = -1) : up s ≠ 0 := by
  have hd : (-1 : K) ≠ 1 := Ne.symm (different one_ne_zero)
  rcases hs with rfl | rfl <;> simp [up,hd]

theorem nonzero_offset {o v s : K} (hs : s ≠ 0) (h : v ∈ level o s) :
    v - o ≠ 0 := by
  intro hz
  have e := level_iff.mp h
  rw [hz,zero_pow (by simp : (5 : ℕ) ≠ 0)] at e
  exact hs e.symm

theorem matched {V : Shore} {β j : Fin 2} {o s v : K} (hs : s = 1 ∨ s = -1)
    (hl : keys V β = level o s) (hn : keys V (opp β) ⊆ level o (-s))
    (hv : v ∈ keys V j) :
    v-o ≠ 0 ∧ bit β * chi (v-o) = bit j * up s := by
  have n : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  rcases fork j β with h | h
  · subst j
    rw [hl] at hv
    have e : chi (v-o) = up s := congrArg up (level_iff.mp hv)
    exact ⟨nonzero_offset n hv,by rw [e]⟩
  · subst j
    have hN := hn hv
    have e : (-(v-o))^5 = s := by
      calc
        _ = -((v-o)^5) := by ring
        _ = s := by rw [level_iff.mp hN,neg_neg]
    have em : chi (-(v-o)) = up s := congrArg up e
    rw [chi_minus] at em
    refine ⟨nonzero_offset (neg_ne_zero.mpr n) hN,?_⟩
    rw [opposite_bit,← em]
    ring

end ConstantFourier
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
