module

public import Cyc22SquareTenArms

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
  {f g u v : Ray11} {d e : Z}

/-- Signed scan of the two character functions for a matrix entry. -/
@[expose] noncomputable def cell (q : ℂ) (w : Frame.MapKey) (σ : Signs) (h y : Z) :=
  scan σ (ray q w h) (ray q w y)

/-- Constancy of each selected column on the row set. -/
@[expose] def Flat (q : ℂ) (w : Frame.MapKey) (σ : Signs) (H Y : Finset Z) :=
  ∀ y ∈ Y, ∃ k : ℂ, ∀ h ∈ H, cell q w σ h y = k

/-- Nontrivial constant linear combination for each pair of distinct selected columns. -/
@[expose] def Line (q : ℂ) (w : Frame.MapKey) (σ : Signs) (H Y : Finset Z) :=
  ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ∃ a b k : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ h ∈ H, a * cell q w σ h y + b * cell q w σ h z = k

/-- Representation of column differences by the two hole characters. -/
@[expose] def Holes (q : ℂ) (w : Frame.MapKey) (σ : Signs) (H Y : Finset Z) (d e : Z) :=
  ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ∃ a b : ℂ, ∀ h ∈ H,
    cell q w σ h y - cell q w σ h z =
      a * ray q w h (-d) + b * ray q w h (-e)

theorem on_diff (D : Diff q w H f) (σ : Signs) (u v : Ray11) {a b k : ℂ}
    (test : ∀ h ∈ H, a*scan σ (ray q w h) u + b*scan σ (ray q w h) v = k) :
    a*scan σ f u + b*scan σ f v = 0 := by
  induction D with
  | @edge x y hx hy =>
      change a*scan σ (fun t => ray q w y t - ray q w x t) u +
        b*scan σ (fun t => ray q w y t - ray q w x t) v = 0
      rw [scan_subL, scan_subL]
      rw [show ∀ p r s t : ℂ, a*(p-r) + b*(s-t) =
        (a*p + b*s) - (a*r + b*t) from fun _ _ _ _ => by ring,test y hy,test x hx,sub_self]
  | sub _ _ i j =>
      rw [scan_subL,scan_subL]
      rw [show ∀ p r s t : ℂ, a*(p-r) + b*(s-t) =
        (a*p + b*s) - (a*r + b*t) from fun _ _ _ _ => by ring,i,j,sub_self]
  | mul m _ i =>
      rw [scan_mulL,scan_mulL]
      rw [show ∀ p r : ℂ, a*(m*p)+b*(m*r)=m*(a*p+b*r)
        from fun _ _ => by ring,i,mul_zero]

theorem on_arm (U : Arm q w Y u) (σ : Signs) (f g : Ray11) {a b : ℂ}
    (test : ∀ y ∈ Y, a*scan σ f (ray q w y) - b*scan σ g (ray q w y) = 0) :
    a*scan σ f u - b*scan σ g u = 0 := by
  induction U with
  | point hy => exact test _ hy
  | sub _ _ i j =>
      rw [scan_subR,scan_subR]
      rw [show ∀ p r s t : ℂ, a*(p-r) - b*(s-t) =
        (a*p - b*s) - (a*r - b*t) from fun _ _ _ _ => by ring,i,j,sub_self]
  | mul m _ i =>
      rw [scan_mulR,scan_mulR]
      rw [show ∀ p r : ℂ, a*(m*p)-b*(m*r)=m*(a*p-b*r)
        from fun _ _ => by ring,i,mul_zero]

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
