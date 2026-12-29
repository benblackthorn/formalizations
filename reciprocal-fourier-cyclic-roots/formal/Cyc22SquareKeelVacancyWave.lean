module

public import Cyc22SquareKeelVacancy

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem retro_retain (q : ℂ) (S : Finset Key) (d : Key → ℂ) (z : Key) :
    retro q (retain S d) z = ∑ t∈S,d t*W q (-z*t) := by
  have e : Finset.univ.filter (fun t => t∈S)=S := by ext i; simp
  unfold retro retain Cyc22.Rect.pad
  simp only [ite_mul,zero_mul,←Finset.sum_filter]
  rw [e]

theorem inside_wave {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (N Y : Finset Key) (v : Key → ℂ) (z : Key) :
    retro q (retain N (fun t => 2*Harbor.tune (W q) Y v t)) z =
    ∑ y∈Y,v y * (2*(∑ t∈N,W q ((y-z)*t))) := by
  rw [retro_retain]
  unfold Harbor.tune
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro t _
  rw [sub_eq_add_neg,add_mul,Shared93.W_add hq]
  ring

theorem spike_sum (Y : Finset Key) (v : Key → ℂ) (z : Key) :
    (∑ y∈Y,v y * (if z=y then (11:ℂ) else 0))=
    if z∈Y then 11*v z else 0 := by
  simp only [mul_ite,mul_zero]
  simp [mul_comm]

theorem retro_assign {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (H N Y : Finset Key) (d v : Key → ℂ) (z : Key) :
    retro q (assign H N d (Harbor.tune (W q) Y v)) z =
      (∑ t∈H,d t*W q (-z*t))+(∑ y∈Y,v y*burst (W q) N y z) := by
  have e : ∀ A B C : Key → ℂ,retro q (fun t => A t+B t-C t) z=
      retro q A z+retro q B z-retro q C z := by
    intro A B C
    simp only [retro,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [show assign H N d (Harbor.tune (W q) Y v)=
      fun t => retain H d t+retain N (fun t => 2*Harbor.tune (W q) Y v t) t-
        Harbor.tune (W q) Y v t from rfl,e,retro_retain,inside_wave hq,retro_at hq]
  simp only [burst,mul_sub,Finset.sum_sub_distrib,spike_sum]
  ring

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
