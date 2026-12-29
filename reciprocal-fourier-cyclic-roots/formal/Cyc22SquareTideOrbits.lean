module

public import Cyc22SquareTideColors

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

theorem power_law {N : Finset Key} {d : Key} (v : 0∉N) (w : N.card≤5)
    (t : 0<N.card) (k : ∀ x∈N,d*x∈N)
    (nz : d≠0) (non : d≠1) (other : d≠ -1) :
    d∈pale ∧ fullColor N := by
  obtain ⟨x,h⟩ := Finset.card_pos.mp t
  have a := k x h
  have b := k _ a
  have c := k _ b
  have e := k _ c
  have f := k _ e
  have z : x≠0 := by rintro rfl; exact v h
  obtain ⟨sz,yes⟩ := test_cycle d x nz non other z
  have u : runFive d x ⊆ N := by
    intro i hi
    simp only [runFive,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact h
    · exact a
    · exact b
    · exact c
    · exact e
  have p : runFive d x=N := Finset.eq_of_subset_of_card_le u (by rw [sz]; exact w)
  rw [p] at yes
  exact yes f

theorem ratio_stable {N : Finset Key} {a b : Key} (an : a≠0)
    (e : silhouette N a=silhouette N b) (x : Key) (h : x∈N) :
    (b/a)*x∈N := by
  have t : -b*x∈silhouette N a := by
    rw [e]
    exact Finset.mem_image.mpr ⟨x,h,rfl⟩
  obtain ⟨y,p,r⟩ := Finset.mem_image.mp t
  have u : y=(b/a)*x := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr an)
    calc
      _ = -b*x := r
      _ = -((b/a*a)*x) := by rw [div_mul_cancel₀ b an,neg_mul]
      _ = -a*((b/a)*x) := by ring
  rw [←u]
  exact p

end Tide
end Regular
end Grading
end Cyc22.Rect
