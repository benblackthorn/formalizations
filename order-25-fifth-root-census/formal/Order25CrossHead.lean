module

public import Order25CrossSplit
import Mathlib.Algebra.Field.ZMod

/-! A leading coefficient controls the fixed phase under a nonzero shift with row order
dividing four. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cross
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets TameRow
open Cycles (v)

variable {A : Type} [AddCommGroup A] [Module F A] {L : Labels}
variable (S : Frame L A) (c : Flat L) (e : F)

theorem key_jordan (x : A × A × A) :
    key c 1 (realize S x) = realize S (Shift.jordan x) := by
  rw [readout,readout,key_mk,eq_mk,relation]
  refine ⟨0,S.put x.1,fun _ => 0,?_⟩
  intro k
  change S.put (Shift.panel 1 x (k+1)) - S.put (Shift.panel 1 (Shift.jordan x) k) =
    0 + k • S.put x.1 - (0:F) • v (L k)
  rw [Shift.transport 1 one_ne_zero,inv_one,one_smul,map_add,map_smul,
    add_comm (S.put (Shift.panel 1 (Shift.jordan x) k)),add_sub_cancel_right,
    zero_add,zero_smul,sub_zero]

theorem held_iff (hr : Fourth S) (he : e ≠ 0) (x : A × A × A) :
    realize S x ∈ Held S c e ↔ x.2.1 = 0 ∧ x.2.2 = 0 := by
  rw [split_iff S c e hr he,key_jordan]
  constructor
  · intro h
    have eq := faithful S h.2
    have a : x.1 + x.2.1 = x.1 := congrArg Prod.fst eq
    have b : x.2.1 + x.2.2 = x.2.1 := congrArg (fun y => y.2.1) eq
    exact ⟨add_left_cancel (a.trans (add_zero _).symm),
      add_left_cancel (b.trans (add_zero _).symm)⟩
  · rintro ⟨ha,hb⟩
    refine ⟨included S x,?_⟩
    apply congrArg (realize S)
    change (x.1+x.2.1,x.2.1+x.2.2,x.2.2) = x
    rw [ha,hb,add_zero,add_zero]
    exact Prod.ext rfl (Prod.ext ha.symm hb.symm)

/-- Embed one coefficient in the first position of a triple, setting the other two to zero. -/
def insertHead : A →ₗ[F] (A × A × A) where
  toFun a := (a,0,0)
  map_add' x y := by
    change (x+y,(0:A),(0:A)) = (x+y,0+0,0+0)
    rw [add_zero]
  map_smul' a x := by
    change (a • x,(0:A),(0:A)) = (a • x,a • (0:A),a • (0:A))
    rw [smul_zero]

/-- For row order dividing four and nonzero shift, one coefficient gives all fixed classes. -/
def leading (hr : Fourth S) (he : e ≠ 0) : A ≃ₗ[F] ↥(Held S c e) := by
  let f := LinearMap.codRestrict (Held S c e) ((realize S).comp insertHead)
    (fun x => (held_iff S c e hr he (insertHead x)).mpr ⟨rfl,rfl⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have q : realize S (insertHead x) = realize S (insertHead y) := congrArg Subtype.val h
    exact congrArg Prod.fst (faithful S q)
  · intro y
    have h := (split_iff S c e hr he y.val).mp y.property
    let w : ↥(Stationary S) := ⟨y.val,h.1⟩
    obtain ⟨x,hx⟩ := (comparison S).surjective w
    have q : realize S x = y.val := congrArg Subtype.val hx
    have t : realize S x ∈ Held S c e := by rw [q]; exact y.property
    obtain ⟨a,b⟩ := (held_iff S c e hr he x).mp t
    have r : insertHead x.1 = x := Prod.ext rfl (Prod.ext a.symm b.symm)
    exact ⟨x.1,Subtype.ext ((congrArg (realize S) r).trans q)⟩

end Order25.RowIncidence.Geometry.Cross
