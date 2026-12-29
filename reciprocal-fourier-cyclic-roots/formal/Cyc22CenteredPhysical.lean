module

public import Cyc22CenteredSide
import Cyc22CenteredReflection

/-!
# Opposite row layers, with the sign selected by the actual majority parity
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

/-- Containment of the short column set in the frame triple. -/
abbrev OnShort (p : Frame) (T : Finset F) : Prop :=
  ∀ d ∈ T, d = p.a ∨ d = p.b ∨ d = p.c

/-- Long column keys among the short sites and the three negative doubles. -/
abbrev OnLong (p : Frame) (T W : Finset F) : Prop :=
  ∀ d ∈ W, d ∈ T ∨ d = -2*p.a ∨ d = -2*p.b ∨ d = -2*p.c

theorem short_zero (q : C22ProjectiveRoot) {p : Frame} {T : Finset F}
    (hs : OnShort p T) (y k z l : F) (w : ℂ) {x : F} (hx : x ∈ band z l T) :
    layerPrice q (side q p y k z l w) x = 0 := by
  obtain ⟨d,hd,rfl⟩ := band_mem.mp hx
  rw [side_price, anchored q _ p _ (hs d hd), mul_zero, mul_zero]

theorem long_value (q : C22ProjectiveRoot) {p : Frame} {T W : Finset F}
    (hs : OnShort p T) (hw : OnLong p T W) (y k z l : F) (w : ℂ)
    {x : F} (hx : x ∈ band z l W) :
    layerPrice q (side q p y (-k) z l w) x =
      w * layerPrice q (side q p y k z l 1) x := by
  obtain ⟨d,hd,rfl⟩ := band_mem.mp hx
  have eq : chord q (k*l) p d = chord q (-(k*l)) p d := by
    rcases hw d hd with h | h
    · rw [anchored q (k*l) p d (hs d h), anchored q (-(k*l)) p d (hs d h)]
    · exact reflected q _ p d h
  rw [side_price, side_price, neg_mul k l, ← eq]
  ring

/-- The two pairings are on the same U,V. In the first case even columns
are the six-site layer; in the second case odd columns are that layer. -/
theorem actual_positive (q : C22ProjectiveRoot) {p : Frame} {R T W : Finset F}
    (hr : OnRows p R) (hs : OnShort p T) (hw : OnLong p T W)
    (y k z l : F) (hk : k ≠ 0) (hn : coM q (k*l) p ≠ 0)
    (U V : Shore) (he : keys U 0 = band y k R) (ho : keys U 1 = band y (-k) R)
    (hc : (keys V 0 = band z l W ∧ keys V 1 = band z l T) ∨
          (keys V 0 = band z l T ∧ keys V 1 = band z l W)) :
    0 < loss q (sites (U,V)) := by
  have left : Within (keys U 0) (side q p y k z l 1) := by
    rw [he]; exact side_within q hr y k z l 1
  have right (w : ℂ) : Within (keys U 1) (side q p y (-k) z l w) := by
    rw [ho]; exact side_within q hr y (-k) z l w
  have nz := side_ne q hr y k z l hk hn
  rcases hc with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · apply positive_of_channels (A := side q p y k z l 1) (B := side q p y (-k) z l (-1))
    refine ⟨left, right (-1), ?_, ?_, fun heq => nz heq.1⟩
    · intro x hx
      rw [h₀] at hx
      rw [layer_add, long_value q hs hw y k z l (-1) hx, neg_one_mul, add_neg_cancel]
    · intro x hx
      rw [h₁] at hx
      rw [layer_sub, short_zero q hs y k z l 1 hx, short_zero q hs y (-k) z l (-1) hx,
        sub_zero]
  · apply positive_of_channels (A := side q p y k z l 1) (B := side q p y (-k) z l 1)
    refine ⟨left, right 1, ?_, ?_, fun heq => nz heq.1⟩
    · intro x hx
      rw [h₀] at hx
      rw [layer_add, short_zero q hs y k z l 1 hx, short_zero q hs y (-k) z l 1 hx,
        add_zero]
    · intro x hx
      rw [h₁] at hx
      rw [layer_sub, long_value q hs hw y k z l 1 hx, one_mul, sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered
end
