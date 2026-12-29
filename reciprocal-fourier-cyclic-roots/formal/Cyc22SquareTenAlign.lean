module

public import Cyc22SquareTenLay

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

theorem push_key (w : Frame.MapKey) (S : Finset Z) (t : Z) :
    Frame.aff w t ∈ push w S ↔ t ∈ S := image_key w S t

theorem push_compl (w : Frame.MapKey) (S : Finset Z) :
    (push w S)ᶜ = push w Sᶜ := by
  ext j
  obtain ⟨i,rfl⟩ := (frame w).surjective j
  change Frame.aff w i ∈ (push w S)ᶜ ↔ Frame.aff w i ∈ push w Sᶜ
  erw [Finset.mem_compl,push_key,push_key,Finset.mem_compl]

/-- Layer pair with the first set complemented before common translation. -/
@[expose] noncomputable def translated (k : Bool) (u : Z) (M N : Finset Z) :=
  Frame.put k (Frame.move (u,0) (Mᶜ,N))

theorem shore_eq (k : Bool) (u : Z) (M N : Finset Z) :
    ocean k (push (u,0) M) (push (u,0) N) = translated k u M N := by
  erw [ocean,push_compl]; rfl

theorem push_both (w : Frame.MapKey) (M N : Finset Z) :
    push w M ∩ push w N = push w (M ∩ N) := by
  ext j
  obtain ⟨i,rfl⟩ := (frame w).surjective j
  change Frame.aff w i ∈ push w M ∩ push w N ↔ Frame.aff w i ∈ push w (M ∩ N)
  erw [Finset.mem_inter,push_key,push_key,push_key,Finset.mem_inter]

theorem push_gaps (w : Frame.MapKey) (M N : Finset Z) :
    (push w M ∪ push w N)ᶜ = push w ((M ∪ N)ᶜ) := by
  ext j
  obtain ⟨i,rfl⟩ := (frame w).surjective j
  change Frame.aff w i ∈ (push w M ∪ push w N)ᶜ ↔ Frame.aff w i ∈ push w ((M ∪ N)ᶜ)
  erw [Finset.mem_compl,Finset.mem_union,push_key,push_key,push_key,
    Finset.mem_compl,Finset.mem_union]

theorem anchored (u : Z) (S : Finset Z) (h : push (u,0) S = {u}) :
    S = {0} := by
  apply Finset.image_injective (Frame.affine_inj (u,0))
  change push (u,0) S = _
  erw [h,Finset.image_singleton,Frame.aff_zero]
  rfl

theorem gaps_size (M N : Finset Z) (total : M.card+N.card=10) :
    ((M ∪ N)ᶜ).card = (M ∩ N).card + 1 := by
  have e := Finset.card_union_add_card_inter M N
  rw [Finset.card_compl,show Fintype.card Z = 11 by decide]
  omega

theorem shift_read {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {k r : Bool} {w : Frame.MapKey} {u : Z} {H Y M N : Finset Z}
    (h : every q (translated k u M N) (coast r w H Y)) :
    Sample q w H Y M N :=
  sample hq (r:=r) (k:=k) ((drift_iff hq u k (Mᶜ,N) (coast r w H Y)).mpr h)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
