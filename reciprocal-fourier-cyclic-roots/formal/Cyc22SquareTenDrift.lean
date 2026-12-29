module

public import Cyc22SquareTenFaces

public section

open RF.CyclicRootRoles.At22 renaming G → Site22

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open Cyc22.LengthInterface.Boundary

/-- Gate translation by the even grid lift of a chosen residue. -/
@[expose] def drift (u : Frame.K) : Gate.Step := (1,Split.tag false u)

theorem moved_tag (u : Frame.K) (b : Bool) (i : Frame.K) :
    Gate.act (drift u) (Split.tag b i) = Split.tag b (Frame.aff (u,0) i) := by
  change 1 * Split.tag b i + Split.tag false u = _
  rw [one_mul]
  have d : ∀ a : Frame.K, ∀ k : Bool, ∀ x : Frame.K,
      Split.tag k x + Split.tag false a = Split.tag k (Frame.aff (a,0) x) := by
    decide
  exact d u b i

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  renaming image_at → image_key

theorem physical_image (r b : Bool) (w : Frame.MapKey) (p : Frame.LayerPair)
    (i : Frame.K) :
    Split.tag b (Frame.aff w i) ∈ Frame.put r (Frame.move w p) ↔
    Split.tag b i ∈ Frame.put r p := by
  rw [← Split.in_layer, ← Split.in_layer, Frame.read_bit, Frame.read_bit]
  by_cases h : b = r
  · rw [ite_eq_left h,ite_eq_left h,Finset.mem_compl,Finset.mem_compl]
    exact not_congr (image_key w p.1 i)
  · rw [ite_eq_right h,ite_eq_right h]
    exact image_key w p.2 i

theorem shift (u : Frame.K) (r : Bool) (p : Frame.LayerPair) :
    Gate.move (drift u) (Frame.put r p) = Frame.put r (Frame.move (u,0) p) := by
  ext j
  obtain ⟨i,rfl⟩ := (Gate.act (drift u)).surjective j
  rw [Gate.moved]
  rcases positions false i with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rw [moved_tag,physical_image]

theorem stay (V : Finset Site22) : Gate.move (1,0) V = V := by
  ext j
  have id : Gate.act (1,0) j = j := by
    change 1 * j + 0 = j
    rw [one_mul,add_zero]
  have h := Gate.moved (1,0) V j
  rw [id] at h
  exact h

theorem drift_iff {q : ℂ} (hq : IsPrimitiveRoot q 22) (u : Frame.K) (k : Bool)
    (p : Frame.LayerPair) (A : Finset Site22) :
    every q (Frame.put k p) A ↔ every q (Frame.put k (Frame.move (u,0) p)) A := by
  have h := carried (A := Frame.put k p) (V := A) hq (drift u) (1,0)
  rw [shift, stay] at h
  exact h

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
