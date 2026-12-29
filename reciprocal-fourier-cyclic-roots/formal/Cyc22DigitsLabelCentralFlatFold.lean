module

public import Cyc22DigitsLabelCentralFlatCross
public import Cyc22SquareTieRank
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- Eleven-by-eleven masks with loss exactly one. -/
@[expose] def lineMasks (q : C22ProjectiveRoot) : Finset Masks :=
  (squareMasks 11).filter fun p => loss q (sites p) = 1

/-- Direction with strictly smaller row than column minority. -/
abbrev Forwards (p : Masks) : Prop :=
  bandMinority p.1 < bandMinority p.2

/-- Forward-oriented masks of loss one. -/
@[expose] def front (q : C22ProjectiveRoot) : Finset Masks :=
  (lineMasks q).filter Forwards

/-- Sum of a bin function over the forward masks. -/
@[expose] def directedRead (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) : ℤ :=
  ∑ p ∈ front q, f (lineBin q p)

/-- Members of a mask family satisfying the joint condition. -/
@[expose] def jointIn (q : C22ProjectiveRoot) (S : Finset Masks) : Finset Masks := by
  classical
  exact S.filter (Joint q)

theorem line_mem {q : C22ProjectiveRoot} {p : Masks} :
    p ∈ lineMasks q ↔ p ∈ squareMasks 11 ∧ loss q (sites p) = 1 :=
  Finset.mem_filter

theorem front_mem {q : C22ProjectiveRoot} {p : Masks} :
    p ∈ front q ↔ p ∈ lineMasks q ∧ Forwards p := Finset.mem_filter

theorem jointIn_mem {q : C22ProjectiveRoot} {p : Masks} {S : Finset Masks} :
    p ∈ jointIn q S ↔ p ∈ S ∧ Joint q p := by
  classical
  rw [jointIn,Finset.mem_filter]

theorem line_cross {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ lineMasks q) :
    cross p ∈ lineMasks q :=
  line_mem.mpr ⟨square_cross (line_mem.mp h).1,
    (loss_cross q p).trans (line_mem.mp h).2⟩

theorem line_no_tie {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ lineMasks q) :
    bandMinority p.1 ≠ bandMinority p.2 := by
  intro he
  obtain ⟨hs,hl⟩ := line_mem.mp h
  obtain ⟨hu,hv⟩ := mem_shape.mp (mem_squareMasks.mp hs).1
  rw [loss_sites,equal_minority_rank q p.1 p.2 (hu.trans hv.symm) he,sub_self] at hl
  exact zero_ne_one hl

theorem cross_swaps {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ lineMasks q) :
    Forwards p ↔ ¬ Forwards (cross p) := by
  obtain ⟨hu,hv⟩ := mem_shape.mp (mem_squareMasks.mp (line_mem.mp h).1).1
  have he := line_no_tie h
  have h₁ := opposite_majority p.1
  have h₂ := opposite_majority p.2
  have h₃ := shore_size p.1
  have h₄ := shore_size p.2
  change Forwards p ↔ ¬ bandMinority p.2ᶜ < bandMinority p.1ᶜ
  unfold Forwards
  unfold bandMinority at he ⊢
  omega

/-- The involution goes from strict front to strict back with
no fixed family, rather than doubling all square counts. -/
theorem front_iff_back (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ front q ↔ cross p ∈ (lineMasks q).filter (fun t => ¬ Forwards t) := by
  rw [front_mem,Finset.mem_filter]
  constructor
  · rintro ⟨hp,ho⟩
    exact ⟨line_cross hp,(cross_swaps hp).mp ho⟩
  · rintro ⟨ht,ho⟩
    have hp := line_cross ht
    rw [cross_involutive p] at hp
    exact ⟨hp,(cross_swaps hp).mpr ho⟩

theorem line_fold (q : C22ProjectiveRoot) (g : Masks → ℤ) :
    (∑ p ∈ lineMasks q, g p) =
      (∑ p ∈ front q, g p) + ∑ p ∈ front q, g (cross p) := by
  let e : Masks ≃ Masks := ⟨cross,cross,cross_involutive,cross_involutive⟩
  have h : (∑ p ∈ front q, g (cross p)) =
      ∑ p ∈ (lineMasks q).filter (fun t => ¬ Forwards t), g p :=
    Finset.sum_equiv e (front_iff_back q) (fun _ _ => rfl)
  rw [h,front,Finset.sum_filter_add_sum_filter_not]

theorem line_read (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) :
    lineSum q f = directedRead q f + directedRead q (fun b => f b.swap) := by
  have ht : lineSum q f = ∑ p ∈ lineMasks q, f (lineBin q p) := by
    rw [lineMasks,Finset.sum_filter,lineSum]
  rw [ht,line_fold]
  refine congrArg ((directedRead q f) + ·) ?_
  exact Finset.sum_congr rfl (fun _ hp =>
    congrArg f (bin_cross (line_mem.mp (front_mem.mp hp).1).2))

theorem joint_fold (q : C22ProjectiveRoot) :
    (jointIn q (lineMasks q)).card = 2 * (jointIn q (front q)).card := by
  classical
  let g : Masks → ℤ := fun p => if Joint q p then 1 else 0
  have hg (p : Masks) : g (cross p) = g p := by
    have he : Joint q (cross p) ↔ Joint q p := by
      refine ⟨fun h => ?_,joint_cross⟩
      simpa only [cross_involutive p] using joint_cross h
    simp only [g,he]
  have h := line_fold q g
  simp only [hg] at h
  have ht (S : Finset Masks) : (∑ p ∈ S, g p) = ((jointIn q S).card : ℤ) := by
    unfold g jointIn
    rw [Finset.sum_boole]
  rw [ht,ht] at h
  omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
