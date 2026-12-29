module

public import Cyc22SquareTenRowProof

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  renaming image_at → image_key
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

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
namespace Residue

/-- Image of the selected keys under the given affine frame. -/
@[expose] def push (w : Frame.MapKey) (s : Finset Z) : Finset Z :=
  s.image (Frame.aff w)

theorem step_raw (a : Z) (h : a ≠ 0) : ∃ n : Fin 10, Frame.fld n.succ = a := by
  have u : ∀ x : Z, x ≠ 0 → ∃ n : Fin 10, Frame.fld n.succ = x := by decide
  exact u a h

theorem endpoint {a b : Z} (ne : a ≠ b) :
    ∃ w : Frame.MapKey, Frame.aff w 0 = a ∧ Frame.aff w 1 = b := by
  obtain ⟨n,diff⟩ := step_raw (b-a) (sub_ne_zero.mpr ne.symm)
  refine ⟨(a,n),Frame.aff_zero _,?_⟩
  change a + Frame.fld n.succ * 1 = b
  rw [diff]
  ring

theorem merge (w v : Frame.MapKey) :
    ∃ u : Frame.MapKey, ∀ T : Finset Z, push w (push v T) = push u T := by
  obtain ⟨n,d⟩ := step_raw (Frame.step w * Frame.step v)
    (mul_ne_zero (step_ne w) (step_ne v))
  refine ⟨(Frame.aff w v.1,n),fun T => ?_⟩
  unfold push
  erw [Finset.image_image]
  apply Finset.image_congr
  intro key _
  let i : Z := key
  change Frame.fld w.1 + Frame.step w * (Frame.fld v.1 + Frame.step v*i) =
    (Frame.fld w.1 + Frame.step w * Frame.fld v.1) + Frame.fld n.succ*i
  rw [d]
  ring

/-- Carry the same affine map on the missing majority keys as on the short shore. -/
theorem recover (w : Frame.MapKey) (S : Finset Z) :
    ∃ H : Finset Z, push w H = S ∧ H.card=S.card := by
  refine ⟨S.image (frame w).symm,?_,Finset.card_image_of_injective _ (frame w).symm.injective⟩
  ext j
  obtain ⟨i,rfl⟩ := (frame w).surjective j
  change Frame.aff w i ∈ (S.image (frame w).symm).image (Frame.aff w) ↔
    Frame.aff w i ∈ S
  erw [image_key]
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
    subst i
    change frame w ((frame w).symm x) ∈ S
    rw [(frame w).apply_symm_apply]
    exact hx
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,(frame w).symm_apply_apply i⟩

theorem locate2 (Y : Finset Z) (s : Y.card=2) :
    ∃ w : Frame.MapKey, Y=push w {0,1} := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp s
  obtain ⟨w,x,y⟩ := endpoint ab
  refine ⟨w,?_⟩
  unfold push
  erw [Finset.image_insert,Finset.image_singleton,x,y]

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
