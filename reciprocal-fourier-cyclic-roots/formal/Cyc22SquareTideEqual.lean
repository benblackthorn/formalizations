module

public import Cyc22SquareTideParity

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

theorem same_shadow {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {N : Finset Key} {a b : Key} (k : 0∉N) (d : a≠b) :
    burst (W q) N 0 a=burst (W q) N 0 b ↔
      a≠0 ∧ b≠0 ∧ silhouette N a=silhouette N b := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := burst_ne hq d h
    refine ⟨x,y,?_⟩
    ext t
    have e := burst_flat hq h t 0
    rw [spike_free x,spike_free y,spike_free x,spike_free y,
      ite_eq_right (key_clear k x),ite_eq_right (key_clear k y)] at e
    by_cases u : t∈silhouette N a <;> by_cases v : t∈silhouette N b <;>
      simp [u,v] at e ⊢
  · rintro ⟨x,y,h⟩
    have e : jetBurst N 0 a=jetBurst N 0 b := by
      funext t
      rw [spike_free x,spike_free y,h]
    rw [←burst_mass (original_wave hq),←burst_mass (original_wave hq),e]

end Tide
end Regular
end Grading
end Cyc22.Rect
