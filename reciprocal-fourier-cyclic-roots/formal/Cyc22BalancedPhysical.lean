module

public import Cyc22BalancedPanel
public import Cyc22BalancedChange
import Cyc22BalancedCommon

/-!
# The shared-site correction and the physical input on each nonzero scale
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem Chart.away_left (h : Chart q U V) {k : F} (hk : k ≠ 0)
    {x : F} (hx : x ≠ 0) (hn : x ∉ (h.panel k hk).X) :
    h.A (h.y+k*x) = 0 := by
  by_contra ha
  change x ∉ (pull h.y k (keys U 0)).erase 0 at hn
  exact hn (Finset.mem_erase.mpr ⟨hx,pull_mem.mpr (h.left _ ha)⟩)

theorem Chart.away_right (h : Chart q U V) {k : F} (hk : k ≠ 0)
    {x : F} (hx : x ≠ 0) (hn : x ∉ (h.panel k hk).Y) :
    h.B (h.y+k*x) = 0 := by
  by_contra hb
  change x ∉ (pull h.y k (keys U 1)).erase 0 at hn
  exact hn (Finset.mem_erase.mpr ⟨hx,pull_mem.mpr (h.right _ hb)⟩)

theorem Chart.signed (h : Chart q U V) {k : F} (hk : k ≠ 0)
    (x : F) (hx : x ≠ 0) :
    ((h.panel k hk).cut.sign x : ℂ) * signal q h.y k h.z (h.A+h.B) x =
    signal q h.y k h.z (h.A-h.B) x := by
  simp only [Panel.cut, signal, Pi.add_apply, Pi.sub_apply]
  by_cases he : x ∈ (h.panel k hk).X
  · have ho : x ∉ (h.panel k hk).Y := fun ho =>
      Finset.disjoint_left.mp (h.panel k hk).sep he ho
    rw [ite_eq_left he, Int.cast_one, h.away_right hk hx ho]
    ring
  · rw [ite_eq_right he, h.away_left hk hx he]
    by_cases ho : x ∈ (h.panel k hk).Y
    · rw [ite_eq_left ho, Int.cast_neg, Int.cast_one]
      ring
    · rw [ite_eq_right ho, h.away_right hk hx ho]
      ring

theorem Chart.physical (h : Chart q U V) {k : F} (hk : k ≠ 0) :
    Physical q (h.panel k hk).cut (signal q h.y k h.z (h.A+h.B)) := by
  constructor
  · intro x hx
    simp only [Panel.cut, Finset.mem_insert, Finset.mem_union, not_or] at hx
    rw [signal, Pi.add_apply, h.away_left hk hx.1 hx.2.1, h.away_right hk hx.1 hx.2.2,
      add_zero, mul_zero]
  · exact signal_live q h.y k h.z hk h.live
  · exact fun d hd => read_zero q h.y k h.z hk h.plus d hd
  · intro d hd e he
    apply sub_eq_zero.mp
    rw [common_drop q _ _ _ (h.signed hk), read_zero q h.y k h.z hk h.minus d hd,
      read_zero q h.y k h.z hk h.minus e he, sub_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
