module

public import Cyc22SquareTideProjection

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

theorem burst_flat {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {N : Finset Key} {a b : Key}
    (e : burst (W q) N 0 a=burst (W q) N 0 b) (i j : Key) :
    jetBurst N 0 a i-jetBurst N 0 b i=jetBurst N 0 a j-jetBurst N 0 b j := by
  let X := jetBurst N 0 a-jetBurst N 0 b
  have u : mass X (W q)=0 := by
    rw [show X=jetBurst N 0 a-jetBurst N 0 b from rfl,mass_sub,
      burst_mass (original_wave hq),burst_mass (original_wave hq),e,sub_self]
  have f := Shared93.Jet.flat hq X u
  exact (f i).trans (f j).symm

theorem reject_endpoint {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {N : Finset Key} {b : Key} (n : b≠0)
    (e : burst (W q) N 0 0=burst (W q) N 0 b) : False := by
  have d := burst_flat hq e 0 1
  obtain ⟨u,r⟩ := parity_mark N 0 0
  obtain ⟨v,s⟩ := parity_mark N b 0
  obtain ⟨w,t⟩ := parity_mark N 0 1
  obtain ⟨x,f⟩ := parity_mark N b 1
  simp [n] at r s t f
  rw [r,s,t,f] at d
  have h : 2*(u-v-w+x)=11 := by linarith only [d]
  exact (by decide : ¬ ((2:ℤ) ∣ 11)) ⟨u-v-w+x,h.symm⟩

theorem burst_ne {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {N : Finset Key} {a b : Key} (n : a≠b)
    (e : burst (W q) N 0 a=burst (W q) N 0 b) : a≠0 ∧ b≠0 := by
  constructor
  · rintro rfl
    exact reject_endpoint hq n.symm e
  · rintro rfl
    exact reject_endpoint hq n e.symm

end Tide
end Regular
end Grading
end Cyc22.Rect
