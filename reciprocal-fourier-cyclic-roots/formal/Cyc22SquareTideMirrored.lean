module

public import Cyc22SquareTideOrbits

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

theorem reflect_subset {N : Finset Key} (h : symmetricKeys N) (a : Key) :
    silhouette N a ⊆ silhouette N (-a) := by
  intro t e
  obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp e
  exact Finset.mem_image.mpr ⟨-x,h x k,by ring⟩

theorem reflect_same {N : Finset Key} (h : symmetricKeys N) (a : Key) :
    silhouette N a=silhouette N (-a) :=
  Finset.Subset.antisymm (reflect_subset h a) (by simpa using reflect_subset h (-a))

/-- Two negation-invariant sets or one monochromatic set and one full class. -/
@[expose] def duet (Z N : Finset Key) : Prop :=
  (symmetricKeys Z ∧ symmetricKeys N) ∨ (oneColor Z ∧ fullColor N)

theorem shadow_rule {N : Finset Key} {a b : Key}
    (v : 0∉N) (w : N.card≤5) (t : 0<N.card)
    (an : a≠0) (bn : b≠0) (d : a≠b) :
    silhouette N a=silhouette N b ↔ duet {a,b} N := by
  constructor
  · intro h
    have k := ratio_stable an h
    have e : b/a*a=b := div_mul_cancel₀ b an
    by_cases m : b/a= -1
    · left
      rw [m,neg_one_mul] at e
      refine ⟨(pair_symmetry a b an bn d).mpr e.symm,?_⟩
      intro x hx
      simpa [m] using k x hx
    · right
      have nz := div_ne_zero bn an
      have non : b/a≠1 := by
        intro one
        rw [one,one_mul] at e
        exact d e
      obtain ⟨r,s⟩ := power_law v w t k nz non m
      exact ⟨by simpa only [e] using ratio_color a (b/a) an r,s⟩
  · rintro (⟨l,r⟩|⟨l,r⟩)
    · rw [(pair_symmetry a b an bn d).mp l]
      exact reflect_same r a
    · rcases r with rfl|rfl
      · exact (same_color a b l).1
      · exact (same_color a b l).2

end Tide
end Regular
end Grading
end Cyc22.Rect
