module

public import BHP12ClockShift
public import BHP12ClockSize

import BHP12ClockKernel

public section

/- Discharge the counting lemma on the synchronized record group.
   There is no assumed rank, order, abstract clock group or orbit data. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.Words.Sync

open Butson.DirectionLaw.Exceptional.Isolation

private theorem still (x : ↥shift.ker) : K x.val.body := by
  have h := x.val.valid
  rw [(in_kernel x.val).mp x.property] at h
  exact h

/-- Regard a realizable stationary action as an element of the displacement kernel. -/
private def liftZero (x : Box) (h : K x) : ↥shift.ker :=
  ⟨⟨0, x, h⟩, (in_kernel ⟨0, x, h⟩).mpr rfl⟩

/-- Select the local tag profile of a displacement-zero element. -/
private def tags (x : ↥shift.ker) : F → Q :=
  Classical.choose (profile x.val.valid)

private theorem tags_read (x : ↥shift.ker) : Tagged x.val.body (tags x) :=
  (Classical.choose_spec (profile x.val.valid)).1

private theorem unique_tags (x : ↥shift.ker) {p : F → Q}
    (hp : Tagged x.val.body p) : p = tags x :=
  (Classical.choose_spec (profile x.val.valid)).2.2 p hp

private theorem pointwise (x y : ↥shift.ker) :
    (x * y).val.body = Isolation.mul x.val.body y.val.body := by
  change cross y.val.travel x.val.body y.val.body = _
  rw [(in_kernel y.val).mp y.property]
  apply box_ext
  intro i d
  simp only [cross, Isolation.mul, sub_zero, true_and]

private theorem tags_mul (x y : ↥shift.ker) : tags (x * y) = tags x + tags y := by
  symm
  apply unique_tags (x * y) (p := tags x + tags y)
  rw [pointwise]
  exact tagged_mul (tags_read x) (tags_read y)

private theorem tags_one : tags 1 = 0 := by
  have h := tags_mul 1 1
  rw [one_mul] at h
  have t := congrArg (fun p : F → Q => -(tags 1) + p) h
  simpa only [neg_add_cancel, neg_add_cancel_left] using t.symm

/-- Local tag homomorphism on the kernel of total displacement. -/
def lanes : ↥shift.ker →* Multiplicative (F → Q) where
  toFun x := Multiplicative.ofAdd (tags x)
  map_one' := ofAdd_eq_one.mpr tags_one
  map_mul' x y := congrArg (fun p : F → Q => Multiplicative.ofAdd p) (tags_mul x y)

theorem lane_image (q : F → Q) : Multiplicative.ofAdd q ∈ lanes.range ↔ Visible q := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨x, h⟩
    change Multiplicative.ofAdd (tags x) = Multiplicative.ofAdd q at h
    have he := Multiplicative.ofAdd.injective h
    rw [← he]
    exact ⟨x.val.body, still x, tags_read x⟩
  · rintro ⟨x, hx, hq⟩
    refine ⟨liftZero x hx, ?_⟩
    exact congrArg (fun p : F → Q => Multiplicative.ofAdd p)
      (unique_tags (liftZero x hx) (p := q) hq).symm

private theorem zero_tags (x : ↥shift.ker) :
    x ∈ lanes.ker ↔ Tagged x.val.body (fun _ => zeroQ) := by
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd (tags x) = 1 ↔ _
  rw [ofAdd_eq_one]
  constructor
  · intro h
    have t := tags_read x
    rw [h] at t
    exact t
  · intro t
    exact (unique_tags x (p := fun _ => zeroQ) t).symm

/-- Identify the kernel of the tag map with stationary actions having trivial tags. -/
private def atKernel :
    ↥lanes.ker ≃ {x : Box // K x ∧ Tagged x (fun _ => zeroQ)} where
  toFun p := ⟨p.val.val.body, still p.val, (zero_tags p.val).mp p.property⟩
  invFun x := ⟨liftZero x.val x.property.1,
    (zero_tags (liftZero x.val x.property.1)).mpr x.property.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact same ((in_kernel p.val.val).mp p.val.property).symm rfl
  right_inv x := Subtype.ext rfl

/-- Parametrize the kernel of the tag map by one of four Klein elements at each site. -/
def coordinates : ↥lanes.ker ≃ (F → Fin 4) := atKernel.trans kernelEquiv

theorem all_sizes :
    Nat.card lanes.ker = 4 ^ 5 ∧ Nat.card lanes.range = 6 ^ 4 ∧
    Nat.card shift.ker = 4 ^ 5 * 6 ^ 4 ∧ Nat.card G = 6635520 :=
  ClockSize.sizes shift onto lanes lane_image coordinates

theorem exact_size : Nat.card G = 6635520 := all_sizes.2.2.2

end Butson.DirectionLaw.Exceptional.Words.Sync
