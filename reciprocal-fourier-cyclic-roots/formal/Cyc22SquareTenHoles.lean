module

public import Cyc22SquareTenSpan

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {σ : Signs} {H Y : Finset Z}
  {f g h u : Ray11} {d e : Z}

theorem on_holes (F : Arm q w H f) (σ : Signs) (u : Ray11) {a b : ℂ}
    (test : ∀ i ∈ H, scan σ (ray q w i) u =
      a*ray q w i (-d)+b*ray q w i (-e)) :
    scan σ f u = a*f (-d)+b*f (-e) := by
  induction F with
  | point hi => exact test _ hi
  | sub _ _ i j => rw [scan_subL,i,j]; ring
  | mul m _ i => rw [scan_mulL,i]; ring

theorem Holes.extend (test : Holes q w σ H Y d e) (U : Diff q w Y u) :
    ∃ a b : ℂ, ∀ i ∈ H, scan σ (ray q w i) u =
      a*ray q w i (-d) + b*ray q w i (-e) := by
  induction U with
  | @edge z y hz hy =>
      by_cases h : y=z
      · subst y
        refine ⟨0,0,fun i _ => ?_⟩
        change scan σ (ray q w i) (fun t => ray q w z t - ray q w z t) = _
        rw [scan_subR, sub_self, zero_mul, zero_mul, add_zero]
      obtain ⟨a,b,L⟩ := test y hy z hz h
      refine ⟨a,b,fun i hi => ?_⟩
      change scan σ (ray q w i) (fun t => ray q w y t - ray q w z t) = _
      rw [scan_subR]
      exact L i hi
  | sub _ _ i j =>
      obtain ⟨a,b,r⟩ := i
      obtain ⟨c,m,s⟩ := j
      refine ⟨a-c,b-m,fun t ht => ?_⟩
      rw [scan_subR,r t ht,s t ht]
      ring
  | mul m _ i =>
      obtain ⟨a,b,r⟩ := i
      refine ⟨m*a,m*b,fun t ht => ?_⟩
      rw [scan_mulR,r t ht]
      ring

theorem Holes.triple (test : Holes q w σ H Y d e)
    (F : Arm q w H f) (G : Arm q w H g) (L : Arm q w H h) (U : Diff q w Y u) :
    TriZero σ d e f g h u := by
  obtain ⟨a,b,z⟩ := test.extend U
  unfold TriZero bracket
  rw [on_holes F σ u z,on_holes G σ u z,on_holes L σ u z]
  ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
