module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveThreePunctured
public import Cyc22EraseLiveThreeMass

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Record both the ordinary evaluation and the *integer* augmentation of
   the error. It is not legitimate to drop a flat constant at digit ten. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
  renaming chi_zero → axis_zero

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
open scoped BigOperators Classical
open First (Packet dot value)
open Parity (weight weight_num weight_add weight_sub weight_times weight_dot)
open Split.Dyad

/-- Simultaneous packet lifts of values and weights differing by multiples of eleven. -/
@[expose] def Tag (q : ℂ) (x y : ℂ) (u v : ℤ) : Prop :=
  ∃ a b : Packet, value q a = y ∧ weight a = v ∧
    x = y + 11 * value q b ∧ u = v + 11 * weight b

variable {q : ℂ} {x y z w : ℂ} {u v m n : ℤ}

theorem Tag.plus (f : Tag q x y u v) (g : Tag q z w m n) :
    Tag q (x+z) (y+w) (u+m) (v+n) := by
  obtain ⟨a,b,e,h,p,r⟩ := f
  obtain ⟨c,d,k,l,i,j⟩ := g
  exact ⟨a+c,b+d,by rw [add,e,k],by rw [weight_add,h,l],
    by rw [add,p,i]; ring,by rw [weight_add,r,j]; ring⟩

theorem Tag.minus (f : Tag q x y u v) (g : Tag q z w m n) :
    Tag q (x-z) (y-w) (u-m) (v-n) := by
  obtain ⟨a,b,e,h,p,r⟩ := f
  obtain ⟨c,d,k,l,i,j⟩ := g
  exact ⟨a-c,b-d,by rw [sub,e,k],by rw [weight_sub,h,l],
    by rw [sub,p,i]; ring,by rw [weight_sub,r,j]; ring⟩

theorem Tag.prod (f : Tag q x y u v) (hq : IsPrimitiveRoot q 22)
    (g : Tag q z w m n) : Tag q (x*z) (y*w) (u*m) (v*n) := by
  obtain ⟨a,b,e,h,p,r⟩ := f
  obtain ⟨c,d,k,l,i,j⟩ := g
  refine ⟨times a c,times a d + times b c + (fun t => 11 * times b d t),
    by rw [multiply hq,e,k],by rw [weight_times,h,l],?_,?_⟩
  · simp only [add,scale,multiply hq,e,k,p,i]
    norm_num; ring
  simp only [weight_add,weight_num,weight_times,h,l,r,j]
  ring

theorem Tag.turn (f : Tag q x y u v) (hq : IsPrimitiveRoot q 22) (j : Axis) :
    Tag q (chi q j*x) (chi q j*y) u v := by
  have unit : Tag q (chi q j) (chi q j) 1 1 :=
    ⟨dot j,0,single q j,weight_dot j,by simp [value],by simp [weight]⟩
  simpa only [one_mul] using unit.prod hq f

theorem entry (hq : IsPrimitiveRoot q 22) (M : Finset Axis) (j i : Axis) :
    Tag q (value q (Probe.raw false M j i)) (2 * Half.summed q false M j i)
      (2*(M.card:ℤ) - 11*(if i=j then 1 else 0)) (2*(M.card:ℤ)) := by
  let a := gather M (fun x => dot (x*(i-j)))
  refine ⟨(fun k => 2 * a k), (fun k => (if i=j then -1 else 0) * dot 0 k),
    ?_,?_,?_,?_⟩
  · simp only [scale,a,together,single,Half.summed,Probe.hand,Bool.false_eq_true,ite_false]
    norm_num
  · simp only [weight_num,a,Parity.weight_gather,weight_dot]
    simp
  · rw [Half.button hq,scale,single,axis_zero]
    split <;> norm_num; ring
  rw [weight_num,weight_dot]
  split <;> ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
end
