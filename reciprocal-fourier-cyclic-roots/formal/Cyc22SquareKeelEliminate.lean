module

public import Cyc22SquareKeelPivot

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem test_at {q : ℂ} {i j a b c d : Key} (ij : i≠j) (G K : Key → ℂ)
    (h : admits q {a,b,c,d} {i,j} G K) :
    test (another q i) (another q j) G K a b c d = 0 := by
  obtain ⟨α,β,w,nz,law⟩ := h
  have v (z : Key) (hz : z∈({a,b,c,d}:Finset Key)) :
      w i*another q i z + w j*another q j z+α*G z+β*K z=0 := by
    have e := law z hz
    rwa [at_two q w ij] at e
  have h₀ := v a (by simp)
  have h₁ := v b (by simp)
  unfold test
  exact wheel_kernel.mpr ⟨α,β,nz,
    drop_free (another q i) (another q j) G K a b c _ _ _ _ h₀ h₁ (v c (by simp)),
    drop_free (another q i) (another q j) G K a b d _ _ _ _ h₀ h₁ (v d (by simp))⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
