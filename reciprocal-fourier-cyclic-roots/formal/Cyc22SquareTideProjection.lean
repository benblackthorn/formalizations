module

public import Cyc22SquareTideSingle

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Image of the selected set under multiplication by the negative input key. -/
@[expose] def silhouette (N : Finset Key) (z : Key) :=
  N.image fun t => -z*t

theorem key_clear {z : Key} {N : Finset Key} (h : 0∉N) (u : z≠0) :
    0∉silhouette N z := by
  intro e
  obtain ⟨x,v,w⟩ := Finset.mem_image.mp e
  have k : -z*x=0 := w
  exact h ((mul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr u) ▸ v)

theorem pulse_sum {a : Key} (h : a≠0) (N : Finset Key) (x : Key) :
    (∑ t∈N,pulse ((0-a)*t) x) =
      if x∈silhouette N a then (1:ℤ) else 0 := by
  have g : (∑ t∈silhouette N a,pulse t x) =
      ∑ t∈N,pulse (-a*t) x := by
    unfold silhouette
    rw [Finset.sum_image]
    intro s _ t _ e
    exact mul_left_cancel₀ (neg_ne_zero.mpr h) e
  simp only [zero_sub,←g]
  simp [pulse]

theorem spike_free {a : Key} (h : a≠0) (N : Finset Key) (x : Key) :
    jetBurst N 0 a x=if x∈silhouette N a then 2 else 0 := by
  simp only [jetBurst,Pi.sub_apply,scale,pulse_sum h N x,ite_eq_right h,zero_mul,sub_zero]
  split <;> norm_num

theorem parity_mark (N : Finset Key) (a x : Key) :
    ∃ k : ℤ, jetBurst N 0 a x=2*k-(if a=0 ∧ x=0 then 11 else 0) := by
  refine ⟨∑ t∈N,pulse ((0-a)*t) x,?_⟩
  simp only [jetBurst,Pi.sub_apply,scale]
  congr 1
  by_cases z : a=0 <;> by_cases e : x=0 <;> simp [pulse,z,e]

end Tide
end Regular
end Grading
end Cyc22.Rect
