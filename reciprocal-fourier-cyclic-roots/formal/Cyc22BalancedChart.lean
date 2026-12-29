module

public import Cyc22SevenSlices
public import Cyc22BalancedPull
import Cyc22PaleyEightNoSpareCuts
import Cyc22CapPhysical
import Cyc22PaleyEightFieldRank

/-!
# The actual signed profile with the long column parity recorded
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- ε always denotes the parity of the long layer. -/
@[expose] noncomputable def largeKeys (V : Shore) (ε : Fin 2) : Finset F :=
  if ε = 0 then keys V 0 else keys V 1

/-- Column keys on the side opposite the designated large layer. -/
@[expose] noncomputable def smallKeys (V : Shore) (ε : Fin 2) : Finset F :=
  if ε = 0 then keys V 1 else keys V 0

/-- Four-by-four row split sharing a key with a six-by-three column split and signals. -/
structure Chart (q : C22ProjectiveRoot) (U V : Shore) where
  /-- Unique key common to the two four-site row layers. -/
  y : F
  /-- Parity of the six-site column layer. -/
  ε : Fin 2
  common : keys U 0 ∩ keys U 1 = {y}
  even : (keys U 0).card = 4
  odd : (keys U 1).card = 4
  large : (largeKeys V ε).card = 6
  small : (smallKeys V ε).card = 3
  /-- Signal supported on the even row layer. -/
  A : Signal
  /-- Signal supported on the odd row layer. -/
  B : Signal
  left : Within (keys U 0) A
  right : Within (keys U 1) B
  plus : Zeros (largeKeys V ε) (ft q (A+B))
  minus : Zeros (smallKeys V ε) (ft q (A-B))
  active : ¬ (A = 0 ∧ B = 0)

/-- Only when the odd column layer is long is the original B negated. -/
theorem chart_of_mask {q : C22ProjectiveRoot} {U V : Shore} (p : (U,V) ∈ balancedOne q) :
    Nonempty (Chart q U V) := by
  rw [balancedOne, Finset.mem_filter] at p
  obtain ⟨h,m,u⟩ := p
  change majority U = 4 at m
  change doubles U = 1 at u
  have hc := (EightField.NoSpare.direct_profiles h (.inr ⟨m,u⟩)).2
  have n : majority V = 6 := hc.elim (fun hh => by have := hh.1; omega) (fun hh => hh.2.2.1)
  have hr := EightField.nine_rank h
  rw [positiveSites, Finset.mem_filter] at h
  have hu : U.card = 8 := (mem_shape.mp h.1).1
  have hv : V.card = 9 := (mem_shape.mp h.1).2
  obtain ⟨A,B,hw⟩ := physical_channels
    (show (c22OrderedFourierMinor q U V).rank < U.card by omega)
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp ((key_inter U).trans u)
  have he := (key_majority U).trans m
  have ht := key_total U
  have hj := (key_majority V).trans n
  have hl := key_total V
  by_cases h₀ : (keys V 0).card = 6
  · exact ⟨⟨y, 0, hy, by omega, by omega, h₀, (show (keys V 1).card = 3 by omega),
      A, B, hw.left, hw.right, hw.plus, hw.minus, hw.nontrivial⟩⟩
  · refine ⟨⟨y, 1, hy, by omega, by omega, (show (keys V 1).card = 6 by omega),
      (show (keys V 0).card = 3 by omega), A, -B, hw.left, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx
      apply hw.right
      simpa only [Pi.neg_apply, neg_ne_zero] using hx
    · rw [← sub_eq_add_neg]
      exact hw.minus
    · rw [sub_neg_eq_add]
      exact hw.plus
    · exact fun hn => hw.nontrivial ⟨hn.1, neg_eq_zero.mp hn.2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
